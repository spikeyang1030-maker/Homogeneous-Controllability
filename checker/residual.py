"""Exact, finite residual-certificate checker. Python 3.10+ with SymPy.

check accepts the frozen checker's data layout. Inputs are trusted local lists
or tuples of plain commuting SymPy symbols, rational polynomial expressions
(+, *, nonnegative integer powers), and exact integers/rationals. No strings.
SymPy is only the expression interface. The verification kernel works over
fractions.Fraction with flat sparse keys and iterative operations.
Invalid syntax raises. A failed inequality yields (False, reason).
Runtime/resource errors propagate. No search and no resource guarantees.
"""
from fractions import Fraction as Q
from itertools import product
from math import ceil
import sympy as S


def rat(a):
    if type(a) is int or type(a) is Q:
        return Q(a)
    if isinstance(a, S.Rational):
        return Q(int(a.p), int(a.q))
    raise ValueError("exact rational expected")


# A key is a sorted tuple of (index, positive exponent). Empty key = 1.
# State indices in f and parameter indices in p,U each start at 0, in
# separate rings. Local time has index -1 only in the trajectory ring.
def add_to(out, p, scale=1):
    for key, c in p.items():
        new = out.get(key, 0) + scale*c
        if new:
            out[key] = new
        else:
            out.pop(key, None)


def multiply(p, q):
    out = {}
    for left, a in p.items():
        for right, b in q.items():
            powers = dict(left)
            for i, e in right:
                powers[i] = powers.get(i, 0) + e
            key = tuple(sorted(powers.items()))
            c = out.get(key, 0) + a*b
            if c:
                out[key] = c
            else:
                out.pop(key, None)
    return out


def power(p, e):
    out = {(): Q(1)}
    while e:
        if e & 1:
            out = multiply(out, p)
        e >>= 1
        if e:
            p = multiply(p, p)
    return out


def parse(expr, symbols):
    """Iterative postorder traversal. No dense multivariate conversion."""
    todo, stack = [(expr, False)], []
    while todo:
        a, ready = todo.pop()
        if isinstance(a, S.Symbol):
            if a not in symbols:
                raise ValueError("unbound symbol")
            stack.append({((symbols[a], 1),): Q(1)})
        elif isinstance(a, (S.Add, S.Mul)):
            if not ready:
                todo.append((a, True))
                todo.extend((v, False) for v in a.args)
                continue
            if isinstance(a, S.Add):
                out = {}
                for _ in a.args:
                    add_to(out, stack.pop())
            else:
                out = {(): Q(1)}
                for _ in a.args:
                    out = multiply(out, stack.pop())
            stack.append(out)
        elif isinstance(a, S.Pow):
            if not isinstance(a.exp, S.Integer) or a.exp < 0:
                raise ValueError("nonnegative integer exponent expected")
            if ready:
                stack.append(power(stack.pop(), int(a.exp)))
            else:
                todo.extend(((a, True), (a.base, False)))
        else:
            c = rat(a)
            stack.append({(): c} if c else {})
    if len(stack) != 1:
        raise ValueError("malformed expression")
    return stack[0]


def degree(key):
    return sum(e for _, e in key)


def evaluate_one(p, index, value):
    out = {}
    for key, c in p.items():
        degrees = dict(key)
        e = degrees.pop(index, 0)
        if e:
            c *= value**e
        add_to(out, {tuple(degrees.items()): c})
    return out


def derivative_time(p):
    out = {}
    for key, c in p.items():
        if key and key[0][0] == -1:
            e = key[0][1]
            newkey = (((-1, e-1),) if e > 1 else ()) + key[1:]
            out[newkey] = e*c
    return out


def compose(f, arc):
    out = {}
    for key, c in f.items():
        term = {(): c}
        for i, e in key:
            term = multiply(term, power(arc[i], e))
        add_to(out, term)
    return out


def box_power(lo, hi, e):
    if e % 2:
        return lo**e, hi**e
    left, right = lo**e, hi**e
    return (0 if lo <= 0 <= hi else min(left, right)), max(left, right)


def enclosures(p, M):
    # Inactive coordinates duplicate identical intervals and can be dropped.
    coords = sorted({i for key in p for i, _ in key})
    for indices in product(range(M), repeat=len(coords)):
        cell = {}
        for i, j in zip(coords, indices):
            cell[i] = ((Q(j, M), Q(j+1, M)) if i == -1
                       else (Q(2*j-M, M), Q(2*j+2-M, M)))
        lower = upper = Q(0)
        for key, c in p.items():
            a = b = c
            for i, e in key:
                lo, hi = box_power(*cell[i], e)
                products = a*lo, a*hi, b*lo, b*hi
                a, b = min(products), max(products)
            lower += a
            upper += b
        yield lower, upper


def check(x, z, t, f, B, U, p, R, eta, beta, M):
    x, z = tuple(x), tuple(z)
    n, k = len(x), len(U)
    symbols = x + z + (t,)
    if (not n or len(z) != n or len(f) != n or len(B) != n or not B[0]
            or not k or len(p) != k or type(M) is not int or M < 1
            or not all(isinstance(a, S.Symbol) and a.is_commutative for a in symbols)
            or len(set(symbols)) != 2*n+1):
        raise ValueError("invalid sizes, symbols or grid")
    m = len(B[0])
    if (any(len(row) != m for row in B) or any(len(row) != m for row in U)
            or any(len(row) != n for row in p)):
        raise ValueError("wrong width")
    R, eta, beta = map(rat, (R, eta, beta))
    if min(R, eta, beta) <= 0:
        raise ValueError("positive R, eta, beta required")
    # Validate all syntax before testing inequalities. Scan even the zero
    # entries of B for type safety, then store only nonzero entries.
    rows = []
    for row in B:
        sparse = {}
        for j, entry in enumerate(row):
            if type(entry) is int and entry == 0:
                continue
            coeff = rat(entry)
            if coeff:
                sparse[j] = coeff
        rows.append(sparse)
    states = {a: i for i, a in enumerate(x)}
    params = {a: i for i, a in enumerate(z)}
    times = {**params, t: -1}
    field = [parse(a, states) for a in f]
    degrees = {degree(key) for row in field for key in row}
    if len(degrees) > 1 or min(degrees, default=2) < 2:
        raise ValueError("homogeneous drift of degree >= 2 required")
    d = next(iter(degrees), 2)
    controls = [[parse(a, params) for a in row] for row in U]
    if any(degree(key) > 1 for row in controls for a in row for key in a):
        raise ValueError("non-affine input")
    arcs = [[parse(a, times) for a in row] for row in p]
    L = d*R**(d-1)*max(sum(map(abs, row.values())) for row in field)
    D = (beta + k*eta)*3**ceil(L)
    if D >= R:
        return False, "误差界过大"
    end = [{} for _ in range(n)]
    for control, arc in zip(controls, arcs):
        if any(evaluate_one(a, -1, 0) != old for a, old in zip(arc, end)):
            return False, "初值或拼接不合"
        end = [evaluate_one(a, -1, 1) for a in arc]
        for i, a in enumerate(arc):
            rhs = compose(field[i], arc)
            for j, c in rows[i].items():
                add_to(rhs, control[j], c)
            residual = derivative_time(a)
            add_to(residual, rhs, Q(-1, k))
            if any(max(-lo, hi)+D >= R for lo, hi in enclosures(a, M)):
                return False, "未证整盒有界"
            if any(max(-lo, hi) >= eta for lo, hi in enclosures(residual, M)):
                return False, "残差过大"
    smallest = None
    for i, a in enumerate(end):
        for sign in (-1, 1):
            face = evaluate_one(a, i, sign)
            for lo, hi in enclosures(face, M):
                margin = (lo if sign > 0 else -hi)-D-beta
                if margin <= 0:
                    return False, "未证严格对面"
                if smallest is None or margin < smallest:
                    smallest = margin
    return True, {"K": k, "L": L, "D": D, "beta": beta, "margin": smallest}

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
    # 不合法候选必须失败。精确的面等号另见 regression.py。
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

