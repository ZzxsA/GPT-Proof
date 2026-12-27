"""Exact finite checks for the controlled dictionary section. Requires only standard-library Python 3.
ChatGPT (OpenAI), with thanks to ZzxsA for initiating and supporting the project.

The entropy theorem and every-root asymptotics are analytical arguments.
These tests check dictionaries, coordinate changes, the conditional sampling
scheme, entropy balance, counts of compatible paths and the cap-five example.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import log


def enc(w):
    """Return p,s for f_w(z)=(p+3**k z)/2**s."""
    p, s = 0, 0
    for j, g in enumerate(w):
        p = p * (1 << g) + 3 ** j
        s += g
    return p, s


def path(k, a, z, alternate=False):
    w = []
    assert z % 3 == a
    assert not alternate or k >= 2
    for i in range(k):
        target = 3 - a if i == 0 and alternate else a
        legal = [g for g in range(1, 7) if (z * (1 << g) - 1) % 9 == 3 * target]
        assert len(legal) == 1
        g = legal[0]
        w.append(g)
        z = (z * (1 << g) - 1) // 3
        assert z % 3 == target
    return tuple(w)


def control_dictionary(k, a):
    words = tuple(path(k, a, a + 3 * j) for j in range(3 ** k))
    assert len(set(words)) == len(words)
    return words


def next_state(z, w, a):
    """Test a forward list of inverse gaps without the affine coefficients."""
    for g in w:
        y = (z << g) - 1
        if y % 3:
            return None
        z = y // 3
        if z % 3 == 0:
            return None
    return z if z % 3 == a else None


def check_dictionary(k, a):
    words = control_dictionary(k, a)
    D = 3 ** k
    for j, w in enumerate(words):
        z = a + 3 * j
        assert next_state(z, w, a) is not None
        if k >= 2:
            alt = path(k, a, z, alternate=True)
            assert alt != w and max(alt) <= 6
            assert next_state(z, alt, a) is not None
        for u in (0, 1, 7):
            zl = z + u * 3 * D
            for idx, v in enumerate(words):
                assert (next_state(zl, v, a) is not None) == (idx == j)
            if k >= 2:
                assert path(k, a, zl, alternate=True) == alt
                assert next_state(zl, alt, a) is not None
    return len(words)


def check_obstruction():
    z = F(1, 13)
    def trit(u):
        assert u.denominator % 3
        return u.numerator * pow(u.denominator, -1, 3) % 3
    assert trit(z) == 1
    available = {}
    for g in range(1, 7):
        y = (z * (1 << g) - 1) / 3
        if y.denominator % 3 and trit(y):
            available[g] = y
    assert set(available) == {4, 6} and available[4] == z
    print("At 1/13 the cap-five legal gap is uniquely 4 and loops.")


def inspect(k, a, normal, n):
    D, N = 3**k, len(normal)
    assert N >= D and len(set(normal)) == N
    assert all(len(w) == k and pow(2, -w[0], 3) == a for w in normal)
    controls = control_dictionary(k, a)
    choices = (normal, controls)

    @lru_cache(maxsize=None)
    def affine(w, modulus):
        # Write z=a+3t. In t-coordinates f_w sends t to u+D*v*t.
        p, s = enc(w)
        c = p + D * a - (1 << s) * a
        assert c % 3 == 0
        v = pow(2, -s, modulus)
        return ((c // 3) * v) % modulus, v

    @lru_cache(maxsize=None)
    def count(z, mask):
        # Independent exact count by the inverse recurrence from the output root.
        if not mask:
            return int(z % 3 == a)
        modulus = 3 * D ** (len(mask) - 1)
        value = 0
        for w in choices[mask[0]]:
            terminal = next_state(z, w, a)
            if terminal is not None:
                value += count(terminal % modulus, mask[1:])
        return value

    output = Counter()
    leaves = 0
    expected_controls = F(0)
    expected_defect = 0.0
    expected_balance = 0.0

    def visit(depth, mask, digits, states, mass, branch_ratio):
        nonlocal leaves, expected_controls, expected_defect, expected_balance
        # At a fixed visible history all compatible word lists have equal mass.
        # states counts hidden prefix affine maps t -> A+B*t,
        # after removing all already emitted output symbols.
        size = sum(states.values())
        assert branch_ratio == size
        root = a + 3 * digits
        assert count(root, mask) == size
        if depth == n:
            leaves += 1
            output[digits] += mass
            expected_controls += mass * sum(mask)
            expected_balance += float(mass) * (log(size) - mask.count(0) * log(N / D))
            return
        modulus = D ** (n - depth)
        mod_next = modulus // D
        groups = [[Counter() for _ in range(D)] for _ in range(2)]
        for (A, B), m in states.items():
            assert B % 3
            for mode, words in enumerate(choices):
                for w in words:
                    u, v = affine(w, modulus)
                    translated = (A + B * u) % modulus
                    x = translated % D
                    new_state = (translated // D, (B * v) % mod_next)
                    groups[mode][x][new_state] += m
        q = [F(sum(g.values()), size * N) for g in groups[0]]
        assert sum(q) == 1
        alpha = 1 / (D * max(q))
        assert F(1, D) <= alpha <= 1
        expected_defect += float(mass * alpha) * sum(
            float(p) * log(float(D * p)) for p in q if p
        )
        for x in range(D):
            assert sum(groups[1][x].values()) == size
            ordinary = alpha * q[x]
            control = F(1, D) - ordinary
            assert ordinary >= 0 and control >= 0 and ordinary + control == F(1, D)
            for mode, prob in enumerate((ordinary, control)):
                if prob:
                    multiplier = (N * q[x]) if mode == 0 else 1
                    visit(depth + 1, mask + (mode,), digits + x * D**depth,
                          groups[mode][x], mass * prob, branch_ratio * multiplier)

    visit(0, (), 0, Counter({(0, 1): 1}), F(1), F(1))
    assert len(output) == D**n
    assert all(p == F(1, D**n) for p in output.values())
    assert abs(expected_balance - expected_defect) < 2e-11
    print(f"k={k}, a={a}, N={N}, n={n}, cylinders={D**n}, visible histories={leaves}, "
          f"E[controls]={float(expected_controls):.6f}, "
          f"entropy surplus={expected_defect:.8f}")


def main():
    check_obstruction()
    controls = sum(check_dictionary(k, a) for k in range(1, 5) for a in (1, 2))
    print(controls, "control words checked, two cap-six return words at every k>=2 test")
    for a in (1, 2):
        g = 1 if a == 2 else 2
        # The first family maps entirely to one first symbol.
        inspect(1, a, tuple((g + 6 * j,) for j in range(4)), 5)
        # Includes overlap between the ordinary and control dictionaries.
        inspect(1, a, tuple((g + 2 * j,) for j in range(5)), 5)
        inspect(1, a, control_dictionary(1, a), 4)
        inspect(2, a, tuple((g, h) for h in range(1, 11)), 3)
    print("All exact compatibility and uniformity checks passed.")


if __name__ == "__main__":
    main()
