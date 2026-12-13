"""Run with python3 -B regression.py. No files are modified by this script."""
from fractions import Fraction as Q
import importlib.util
from pathlib import Path
import sys
import sympy as S
import residual as new


def require(test, label):
    if not test:
        raise AssertionError(label)


def test(name, inputs, expected=None, margin=None):
    ok, info = new.check(**inputs)
    require(ok == (expected is None), (name, ok, info))
    if not ok:
        require(info == expected, (name, expected, info))
        print(name, 'REJECT', info)
    else:
        if margin is not None:
            require(info['margin'] == margin, (name, margin, info))
        print(name, 'ACCEPT', ' '.join(f'{k}={v}' for k, v in info.items()))
    return info


def high(n):
    x, z, t = S.symbols(f'x:{n}'), S.symbols(f'z:{n}'), S.Symbol('t')
    return dict(x=x, z=z, t=t, f=[x[0]**2]+[0]*(n-1),
                B=[[0]*i+[1]+[0]*(n-1-i) for i in range(n)],
                U=[[q/100 for q in z]], p=[[t*q/100 for q in z]],
                R=S.Rational(1, 4), eta=S.Rational(1, 5000),
                beta=S.Rational(1, 1000), M=1)


def boundary_tests():
    x, z, t = S.symbols("x z t")
    two = dict(x=[x], z=[z], t=t, f=[0], B=[[1]], U=[[z], [z]],
               p=[[t*z/2], [(1+t)*z/2]], R=2, eta=Q(1, 16),
               beta=Q(1, 8), M=1)
    one = high(1)
    test("two holds", two, margin=Q(5, 8))
    test("one hold", one, margin=Q(27, 5000))
    test("bad joint", dict(two, p=[[t*z/2], [(2+t)*z/2]]), "初值或拼接不合")
    test("R equality", dict(two, R=Q(5, 4)), "未证整盒有界")
    test("eta equality", dict(one, eta=Q(1, 10000)), "残差过大")
    test("face equality", dict(two, beta=Q(1, 4), eta=Q(1, 4)), "未证严格对面")
    fake = dict(two, f=[x**2/1000], B=[[0]], U=[[0]]*4,
                p=[[(j+t)*z/4] for j in range(4)], R=5,
                eta=Q(13, 50), beta=Q(1, 100))
    require(3*(fake["eta"]+fake["beta"])+fake["beta"] < 1, "weak bound")
    require(3*(4*fake["eta"]+fake["beta"]) == Q(63,20), "correct bound")
    test("lost K would pass", fake, "未证严格对面")
    test("blow-up input", dict(one, U=[[4]]), "残差过大")
    for invalid in (dict(one, f=[one["x"][0]+1]), dict(two, U=[[z*z], [z]]),
                    dict(one, eta=0.0002), dict(two, p=[[t*z/2], [x]])):
        try:
            new.check(**invalid)
        except ValueError:
            continue
        raise AssertionError("invalid input was classified")
    print("4 syntax errors correctly raised ValueError")


def high_tests(n):
    data = high(n)
    info = test(f"B n={n}", data, margin=Q(27, 5000))
    require((info["L"], info["D"]) == (Q(1, 2), Q(9, 2500)), "high L,D")
    # Move the only nonzero row and force simultaneous first/last substitution.
    x = data['x']
    mixed = dict(data, f=[0]*(n-1)+[x[-1]*x[0]], M=2)
    test("mixed first/last M=2", mixed, margin=Q(27, 5000))
    test("mixed equality", dict(mixed, eta=Q(1, 10000)), "残差过大")
    # Final face is wrong, although all differential residuals stay small.
    inputs, path = data["U"][0][:], data["p"][0][:]
    inputs[-1], path[-1] = -inputs[-1], -path[-1]
    test("reversed last face", dict(data, U=[inputs], p=[path]), "未证严格对面")


def cross_check():
    """Independent small, exact comparison with the frozen implementation."""
    path = Path(__file__).resolve().with_name("baseline.py")
    spec = importlib.util.spec_from_file_location("frozen", path)
    old = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)
    count = 0
    for case in old.examples():
        for M in (1, 2, 3):
            for factor in (S.Rational(1, 100), 1, 20, 10000000):
                problem = dict(case, M=M, beta=factor*case["beta"])
                require(new.check(**problem) == old.check(**problem), (M, factor))
                count += 1
    print(count, "small exact comparisons with frozen check() passed")


def main():
    print("Python", sys.version.split()[0], "SymPy", S.__version__,
          "recursion limit", sys.getrecursionlimit())
    new.self_test()
    boundary_tests()
    high_tests(1000)
    if sys.argv[1:] != ["--standalone"]:
        cross_check()
    print("PASS")


if __name__ == "__main__":
    main()

