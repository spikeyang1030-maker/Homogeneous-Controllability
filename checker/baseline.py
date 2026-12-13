"""模块 A 的有限证书检查。Python 3 + SymPy，运行 python3 -B residual.py 做回归。

输入按本地可信 SymPy 多项式对象传入，不解析外部表达式字符串。
x,z 分别为 n 个符号的序列，t 为段内时间符号，f 为 x 的齐次向量，
B 为常矩阵，U[j] 是 z 的仿射控制，p[j] 是 (t,z) 的近似轨迹。
每段实际时长 1/len(U)，R,eta,beta 是正有理数，M 是每轴等分数。
check 返回 (是否通过, 说明)，错误格式抛出 ValueError 等异常。
只检查传入的有限证书，不进行无界搜索。失败不蕴含不可控。
"""
from itertools import product
import sympy as S


def rat(value):
    if type(value) is int or isinstance(value, S.Rational):
        return S.Rational(value)
    raise ValueError("只允许精确有理数")


def poly(expr, variables):
    if type(expr) is not int and not isinstance(expr, S.Expr):
        raise ValueError("只允许整数或精确 SymPy 表达式")
    e = S.sympify(expr)
    if e.has(S.Float) or not e.free_symbols <= set(variables):
        raise ValueError("浮点数或变量不符")
    p = S.Poly(e, *variables, domain=S.QQ)
    if S.expand(p.as_expr()-e) != 0:
        raise ValueError("系数不能精确转为有理数")
    return p


def mul(a, b):
    values = [x*y for x in a for y in b]
    return min(values), max(values)


def power(a, n):
    lo, hi = a
    if not n:
        return (1, 1)
    if n % 2:
        return lo**n, hi**n
    return (0 if lo <= 0 <= hi else min(lo**n, hi**n), max(lo**n, hi**n))


def bounds(terms, cell):
    lower = upper = 0
    for alpha, coeff in terms:
        seg = (coeff, coeff)
        for interval, exponent in zip(cell, alpha):
            if exponent:
                seg = mul(seg, power(interval, exponent))
        lower += seg[0]
        upper += seg[1]
    return lower, upper


def check(x, z, t, f, B, U, p, R, eta, beta, M):
    x, z = tuple(x), tuple(z)
    variables = (t,)+z
    n, k = len(x), len(U)
    if (not n or len(z) != n or not k or len(p) != k or len(f) != n
        or len(B) != n or not B[0] or len(set(x+variables)) != 2*n+1
        or not all(isinstance(s, S.Symbol) for s in x+variables)
        or type(M) is not int or M < 1):
        raise ValueError("维数或网格不合法")
    R, eta, beta = map(rat, (R, eta, beta))
    if min(R, eta, beta) <= 0:
        raise ValueError("R、eta、beta 应为正")
    m = len(B[0])
    if any(len(row) != m for row in list(B)+list(U)) or any(len(row) != n for row in p):
        raise ValueError("矩阵宽度不符")
    B = [[rat(c) for c in row] for row in B]
    f = [poly(a, x) for a in f]
    degrees = {sum(a) for row in f for a, c in row.terms() if c}
    if len(degrees) > 1 or min(degrees, default=2) < 2:
        raise ValueError("漂移不是 d≥2 次齐次")
    d = next(iter(degrees), 2)
    L = d*R**(d-1)*max(sum(abs(c) for c in row.coeffs()) for row in f)
    D = (beta + k*eta)*3**S.ceiling(L)
    if D >= R:
        return False, "误差界过大"
    grid = [(S.Rational(2*i-M, M), S.Rational(2*i+2-M, M)) for i in range(M)]
    time = [(S.Rational(i, M), S.Rational(i+1, M)) for i in range(M)]
    end = [S.Integer(0)]*n
    for j in range(k):
        control = [poly(u, z) for u in U[j]]
        if any(u.total_degree() > 1 for u in control):
            raise ValueError("控制不是仿射函数")
        arc = [poly(a, variables) for a in p[j]]
        val = [a.as_expr() for a in arc]
        if any(S.expand(a.subs(t, 0)-old) != 0 for a, old in zip(val, end)):
            return False, "初值或拼接不合"
        end = [a.subs(t, 1) for a in val]
        state = dict(zip(x, val))
        for i, a in enumerate(arc):
            forcing = sum(c*u.as_expr() for c, u in zip(B[i], control))
            odef = (f[i].as_expr().xreplace(state)+forcing)/k
            residual = poly(a.diff(t).as_expr()-odef, variables).terms()
            terms = a.terms()
            for cell in product(time, *([grid]*n)):
                if max(map(abs, bounds(terms, cell)))+D >= R:
                    return False, "未证整盒有界"
                if max(map(abs, bounds(residual, cell))) >= eta:
                    return False, "残差过大"
    smallest = None
    for i, end_i in enumerate(end):
        for sign in (-1, 1):
            terms = poly(sign*end_i.subs(z[i], sign), z).terms()
            for cell in product(*([grid]*n)):
                margin = bounds(terms, cell)[0]-D-beta
                if margin <= 0:
                    return False, "未证严格对面"
                if smallest is None or margin < smallest:
                    smallest = margin
    return True, {"K":k, "L":L, "D":D, "beta":beta, "margin":smallest}


def examples():
    # 非零残差，x'=x²+u。近似取 p=tz/100，残差为 -p²。
    x, y, r, s, t = S.symbols("x y r s t")
    single = dict(x=[x], z=[r], t=t, f=[x*x], B=[[1]], U=[[r/100]],
                  p=[[t*r/100]], R=S.Rational(1, 4), eta=S.Rational(1, 5000),
                  beta=S.Rational(1, 1000), M=1)
    # 欠驱动 x'=u, y'=x³，四段等长。先计算前后两段的幅值导数。
    a, b = S.symbols("a b")
    def integrate(words):
        state, answer = [0, 0], []
        for u in words:
            X = S.expand(state[0]+u*t/4)
            Y = S.expand(state[1]+S.integrate(S.expand(X**3/4), (t, 0, t)))
            answer.append([X, Y])
            state = [X.subs(t, 1), Y.subs(t, 1)]
        return answer, S.Matrix(state)
    _, target = integrate([1+a, -1, -1, 1+b])
    J = target.jacobian([a, b]).subs({a:0, b:0})
    if J.det() == 0 or target.subs({a:0, b:0}) != S.zeros(2, 1):
        raise AssertionError("非正则参考环路")
    delta = S.Rational(1, 100000)
    da, db = J.inv() * S.Matrix([r*delta, s*delta])
    words = [1+da, -1, -1, 1+db]
    arcs, _ = integrate(words)
    two = dict(x=[x,y], z=[r,s], t=t, f=[0,x**3], B=[[1],[0]],
               U=[[u] for u in words], p=arcs, R=1, eta=delta/1000,
               beta=delta/1000, M=1)
    return single, two


def self_test():
    first, second = examples()
    for a in (first, second):
        ok, info = check(**a)
        if not ok:
            raise AssertionError(info)
        print("ACCEPT", info)
    # 不合法候选必须失败。包括面上等号、段间跳变、漏掉巨大残差。
    broken = [
        dict(first, eta=S.Rational(1, 10000)),
        dict(first, R=S.Rational(1, 100)),
        dict(first, beta=S.Rational(1,100)),
        dict(first, f=[0], U=[[0]], p=[[0]]),
        dict(first, U=[[4]], p=[[0]]),
        dict(second, p=[second["p"][0]]*4),
    ]
    for bad in broken:
        ok, info = check(**bad)
        if ok:
            raise AssertionError(("错误接受", info))
        print("REJECT", info)
    print("通过 2 个正证书与 6 个反向测试。")


if __name__ == "__main__":
    self_test()

