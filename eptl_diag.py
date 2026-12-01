"""Exact universal-cover diagrammatic implementation of L(N, N') and EPTL_N(beta)."""
from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, Tuple, List, Union


@dataclass(frozen=True)
class Diagram:
    """Canonical connectivity diagram in L(N, N') via universal cover."""
    N: int
    Np: int
    top: Tuple[Tuple[str, int, int], ...]  # len N; entry i-1 is ('T'|'B', shift, node_1based)
    bot: Tuple[Tuple[str, int, int], ...]  # len Np; entry j-1 is ('T'|'B', shift, node_1based)
    n_nc: int = 0

    def __post_init__(self):
        assert len(self.top) == self.N
        assert len(self.bot) == self.Np
        assert (self.N + self.Np) % 2 == 0
        assert self.n_nc >= 0


def identity_diag(N: int) -> Diagram:
    top = tuple(('B', 0, i) for i in range(1, N + 1))
    bot = tuple(('T', 0, i) for i in range(1, N + 1))
    return Diagram(N, N, top, bot, 0)


def omega_diag(N: int) -> Diagram:
    if N == 0:
        return Diagram(0, 0, (), (), 1)  # f
    top = []
    for i in range(1, N + 1):
        if i < N:
            top.append(('B', 0, i + 1))
        else:
            top.append(('B', 1, 1))
    bot = []
    for j in range(1, N + 1):
        if j == 1:
            bot.append(('T', -1, N))
        else:
            bot.append(('T', 0, j - 1))
    return Diagram(N, N, tuple(top), tuple(bot), 0)


def omega_inv_diag(N: int) -> Diagram:
    if N == 0:
        return Diagram(0, 0, (), (), 1)  # f
    top = []
    for i in range(1, N + 1):
        if i == 1:
            top.append(('B', -1, N))
        else:
            top.append(('B', 0, i - 1))
    bot = []
    for j in range(1, N + 1):
        if j < N:
            bot.append(('T', 0, j + 1))
        else:
            bot.append(('T', 1, 1))
    return Diagram(N, N, tuple(top), tuple(bot), 0)


def c_diag(N: int, j: int) -> Diagram:
    """c_{N, j} in L(N-2, N), for 0 <= j <= N-1 (N >= 2)."""
    assert N >= 2 and 0 <= j <= N - 1
    top = []
    bot = [None] * N
    if j == 0:
        # inner N (period 0) pairs with inner 1 (period 1)
        bot[N - 1] = ('B', 1, 1)
        bot[0] = ('B', -1, N)
        for i in range(1, N - 1):
            top.append(('B', 0, i + 1))
            bot[i] = ('T', 0, i)
    else:
        # inner j and j+1 pair in same period
        bot[j - 1] = ('B', 0, j + 1)
        bot[j] = ('B', 0, j)
        for i in range(1, j):
            top.append(('B', 0, i))
            bot[i - 1] = ('T', 0, i)
        for i in range(j, N - 1):
            top.append(('B', 0, i + 2))
            bot[i + 1] = ('T', 0, i)
    return Diagram(N - 2, N, tuple(top), tuple(bot), 0)


def cdag_diag(N: int, j: int) -> Diagram:
    """c^dag_{N, j} in L(N, N-2), for 0 <= j <= N-1 (N >= 2)."""
    assert N >= 2 and 0 <= j <= N - 1
    c = c_diag(N, j)
    # Adjoint swaps top and bot, negating/preserving shifts?
    # Wait: radial reflection swaps outer <-> inner!
    # In radial reflection, outer (0, i) <-> inner (0, i), and shift s stays s!
    # Let's double check: in c_{N,0}, inner (0,N) pairs with inner (1,1).
    # In c^dag_{N,0}, outer (0,N) pairs with outer (1,1), outer (0,i+1) pairs with inner (0,i).
    # Indeed! Swapping T<->B and top<->bot gives the exact adjoint!
    new_top = tuple(('T' if kind == 'B' else 'B', s, node) for (kind, s, node) in c.bot)
    new_bot = tuple(('T' if kind == 'B' else 'B', s, node) for (kind, s, node) in c.top)
    return Diagram(N, N - 2, new_top, new_bot, c.n_nc)


def e_diag(N: int, j: int) -> Diagram:
    """e_{N, j} = c^dag_{N, j} c_{N, j} in L(N, N), 0 <= j <= N-1 (N >= 2)."""
    assert N >= 2 and 0 <= j <= N - 1
    top = [('B', 0, i) for i in range(1, N + 1)]
    bot = [('T', 0, i) for i in range(1, N + 1)]
    if j == 0:
        top[N - 1] = ('T', 1, 1)
        top[0] = ('T', -1, N)
        bot[N - 1] = ('B', 1, 1)
        bot[0] = ('B', -1, N)
    else:
        top[j - 1] = ('T', 0, j + 1)
        top[j] = ('T', 0, j)
        bot[j - 1] = ('B', 0, j + 1)
        bot[j] = ('B', 0, j)
    return Diagram(N, N, tuple(top), tuple(bot), 0)


def compose_diagrams(d1: Diagram, d2: Diagram) -> Tuple[Diagram, int]:
    """Compose d1 in L(N, N') and d2 in L(N', N'').
    Returns (resulting Diagram in L(N, N''), n_contractible_loops).
    """
    assert d1.Np == d2.N
    N, Nm, Np = d1.N, d1.Np, d2.Np

    def step_from_d1_bot(p: int, node: int):
        kind, s, nxt = d1.bot[node - 1]
        if kind == 'T':
            return ('TOP', p + s, nxt)
        else:
            return ('MID_D2', p + s, nxt)

    def step_from_d2_top(p: int, node: int):
        kind, s, nxt = d2.top[node - 1]
        if kind == 'B':
            return ('BOT', p + s, nxt)
        else:
            return ('MID_D1', p + s, nxt)

    def trace_from_top(i: int):
        kind, s, nxt = d1.top[i - 1]
        if kind == 'T':
            return ('T', s, nxt)
        # enters middle at d2.top (p=s, node=nxt)
        state = ('MID_D2', s, nxt)
        while True:
            where, p, node = state
            if where == 'TOP':
                return ('T', p, node)
            if where == 'BOT':
                return ('B', p, node)
            if where == 'MID_D2':
                # traverse d2 from top (p, node)
                k2, s2, n2 = d2.top[node - 1]
                if k2 == 'B':
                    return ('B', p + s2, n2)
                state = ('MID_D1', p + s2, n2)
            else:
                # MID_D1: traverse d1 from bot (p, node)
                k1, s1, n1 = d1.bot[node - 1]
                if k1 == 'T':
                    return ('T', p + s1, n1)
                state = ('MID_D2', p + s1, n1)

    def trace_from_bot(j: int):
        kind, s, nxt = d2.bot[j - 1]
        if kind == 'B':
            return ('B', s, nxt)
        state = ('MID_D1', s, nxt)
        while True:
            where, p, node = state
            if where == 'TOP':
                return ('T', p, node)
            if where == 'BOT':
                return ('B', p, node)
            if where == 'MID_D1':
                k1, s1, n1 = d1.bot[node - 1]
                if k1 == 'T':
                    return ('T', p + s1, n1)
                state = ('MID_D2', p + s1, n1)
            else:
                k2, s2, n2 = d2.top[node - 1]
                if k2 == 'B':
                    return ('B', p + s2, n2)
                state = ('MID_D1', p + s2, n2)

    new_top = tuple(trace_from_top(i) for i in range(1, N + 1))
    new_bot = tuple(trace_from_bot(j) for j in range(1, Np + 1))

    # Count closed loops among middle nodes!
    # A middle segment is an edge of d1.bot (connecting two middle nodes) or d2.top (connecting two middle nodes).
    # Actually, let's track directed steps starting at ('MID_D2', 0, m) for m=1..Nm (or 'MID_D1').
    # Every closed loop visits a cycle of middle nodes in period-equivalence classes.
    # Specifically, build the bipartite involution on {1..Nm} x {'D1', 'D2'}?
    # Wait: a node m in 1..Nm has:
    # - if d1.bot[m-1][0] == 'B': paired with (d1.bot[m-1][2], shift=d1.bot[m-1][1]) on D1 side
    # - if d2.top[m-1][0] == 'T': paired with (d2.top[m-1][2], shift=d2.top[m-1][1]) on D2 side
    # Only middle nodes where BOTH d1.bot and d2.top pair internally can belong to a closed loop!
    # Wait: no, a loop only closes if EVERY node on it is internal on both sides!
    # Let's trace from (0, m) entering D2 side: if it hits TOP or BOT, not a closed loop.
    # Otherwise, it cycles in middle nodes! We record visited (side, node_mod) to avoid double counting.
    visited = set()
    n_contractible = 0
    n_nc_new = d1.n_nc + d2.n_nc

    for m in range(1, Nm + 1):
        if m in visited:
            continue
        # Check if m is part of a closed loop by starting at ('MID_D2', 0, m)
        path = []
        where, p, node = 'MID_D2', 0, m
        is_closed = False
        first_p_for = {}
        while True:
            key = (where, node)
            if key in first_p_for:
                dp = p - first_p_for[key]
                is_closed = True
                break
            first_p_for[key] = p
            path.append(node)
            if where == 'MID_D2':
                k2, s2, n2 = d2.top[node - 1]
                if k2 == 'B':
                    break
                where, p, node = 'MID_D1', p + s2, n2
            else:
                k1, s1, n1 = d1.bot[node - 1]
                if k1 == 'T':
                    break
                where, p, node = 'MID_D2', p + s1, n1
        if is_closed:
            for nd in path:
                visited.add(nd)
            if dp == 0:
                n_contractible += 1
            else:
                assert abs(dp) == 1, f"Unexpected winding dp={dp}"
                n_nc_new += 1

    # Check if there are bridges: if so, n_nc_new should be 0?
    # Wait: what if d1 has k=0 (with n_nc > 0) and d2 has k>0? Then the result has k=0 (no bridges), so n_nc_new stays!
    # What if there are bridges in the result? Then neither d1 nor d2 could have k=0, so d1.n_nc == d2.n_nc == 0, and any closed loop in middle can't encircle the inner boundary!
    has_bridges = any(k == 'B' for (k, _, _) in new_top)
    if has_bridges:
        assert n_nc_new == 0, "Non-contractible loop formed despite bridges!"

    return Diagram(N, Np, new_top, new_bot, n_nc_new), n_contractible


# Formal linear combinations of Diagrams over Fraction (or polynomial in beta, or fixed beta)
class LinComb:
    def __init__(self, coeffs: Dict[Diagram, Fraction] = None):
        self.coeffs: Dict[Diagram, Fraction] = {}
        if coeffs:
            for d, c in coeffs.items():
                if c != 0:
                    self.coeffs[d] = self.coeffs.get(d, Fraction(0)) + Fraction(c)
                    if self.coeffs[d] == 0:
                        del self.coeffs[d]

    @classmethod
    def single(cls, d: Diagram, c: Fraction = Fraction(1)):
        return cls({d: Fraction(c)})

    def __add__(self, other: 'LinComb') -> 'LinComb':
        res = dict(self.coeffs)
        for d, c in other.coeffs.items():
            res[d] = res.get(d, Fraction(0)) + c
            if res[d] == 0:
                del res[d]
        return LinComb(res)

    def __sub__(self, other: 'LinComb') -> 'LinComb':
        res = dict(self.coeffs)
        for d, c in other.coeffs.items():
            res[d] = res.get(d, Fraction(0)) - c
            if res[d] == 0:
                del res[d]
        return LinComb(res)

    def scale(self, s: Fraction) -> 'LinComb':
        if s == 0:
            return LinComb()
        return LinComb({d: c * s for d, c in self.coeffs.items()})

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, LinComb):
            return False
        return self.coeffs == other.coeffs

    def __repr__(self) -> str:
        if not self.coeffs:
            return "0"
        return " + ".join(f"{c}*{d}" for d, c in self.coeffs.items())


def mul_lin(a: LinComb, b: LinComb, beta: Fraction) -> LinComb:
    res: Dict[Diagram, Fraction] = {}
    for d1, c1 in a.coeffs.items():
        for d2, c2 in b.coeffs.items():
            d, n_c = compose_diagrams(d1, d2)
            w = c1 * c2 * (beta ** n_c)
            if w != 0:
                res[d] = res.get(d, Fraction(0)) + w
                if res[d] == 0:
                    del res[d]
    return LinComb(res)


def run_self_tests():
    betas = [Fraction(0), Fraction(1), Fraction(-2), Fraction(7, 3)]
    for beta in betas:
        # Test EPTL relations for N = 2, 3, 4, 5
        for N in [2, 3, 4, 5]:
            om = LinComb.single(omega_diag(N))
            omi = LinComb.single(omega_inv_diag(N))
            idn = LinComb.single(identity_diag(N))
            assert mul_lin(om, omi, beta) == idn
            assert mul_lin(omi, om, beta) == idn
            for j in range(N):
                ej = LinComb.single(e_diag(N, j))
                # e_j == c_j^dag c_j
                cj = LinComb.single(c_diag(N, j))
                cjd = LinComb.single(cdag_diag(N, j))
                assert ej == mul_lin(cjd, cj, beta), f"e_{j} != c^dag c for N={N}"
                # e_j^2 = beta e_j
                assert mul_lin(ej, ej, beta) == ej.scale(beta)
                # Omega e_j Omega^-1 = e_{j-1}
                ej_prev = LinComb.single(e_diag(N, (j - 1) % N))
                assert mul_lin(mul_lin(om, ej, beta), omi, beta) == ej_prev
            if N > 2:
                for j in range(N):
                    ej = LinComb.single(e_diag(N, j))
                    ej1 = LinComb.single(e_diag(N, (j + 1) % N))
                    assert mul_lin(mul_lin(ej, ej1, beta), ej, beta) == ej
                # Omega^2 e_1 = e_{N-1}...e_1
                lhs = mul_lin(mul_lin(om, om, beta), LinComb.single(e_diag(N, 1)), beta)
                rhs = LinComb.single(e_diag(N, N - 1))
                for k in range(N - 2, 0, -1):
                    rhs = mul_lin(rhs, LinComb.single(e_diag(N, k)), beta)
                assert lhs == rhs, f"Omega^2 e_1 failed for N={N}"
            else:
                # N == 2: Omega^2 e_j = e_j
                for j in range(2):
                    ej = LinComb.single(e_diag(2, j))
                    assert mul_lin(mul_lin(om, om, beta), ej, beta) == ej

        # Test ALL c-relations (2.5a)-(2.5i) for N = 2, 3, 4, 5!
        for N in [2, 3, 4, 5]:
            id_nm2 = LinComb.single(identity_diag(N - 2))
            # (2.5a): c_{N,j} c_{N+2,k}
            for j in range(1, N):
                for k in range(1, N + 2):
                    lhs = mul_lin(LinComb.single(c_diag(N, j)), LinComb.single(c_diag(N + 2, k)), beta)
                    if j <= k - 2:
                        rhs = mul_lin(LinComb.single(c_diag(N, k - 2)), LinComb.single(c_diag(N + 2, j)), beta)
                        assert lhs == rhs, f"(2.5a) failed N={N}, j={j}, k={k}"
                    elif j >= k:
                        rhs = mul_lin(LinComb.single(c_diag(N, k)), LinComb.single(c_diag(N + 2, j + 2)), beta)
                        assert lhs == rhs, f"(2.5a) failed N={N}, j={j}, k={k}"
            # (2.5b): c^dag_{N+2,j} c^dag_{N,k}
            for j in range(1, N + 2):
                for k in range(1, N):
                    lhs = mul_lin(LinComb.single(cdag_diag(N + 2, j)), LinComb.single(cdag_diag(N, k)), beta)
                    if j <= k:
                        rhs = mul_lin(LinComb.single(cdag_diag(N + 2, k + 2)), LinComb.single(cdag_diag(N, j)), beta)
                        assert lhs == rhs
                    elif j >= k + 2:
                        rhs = mul_lin(LinComb.single(cdag_diag(N + 2, k)), LinComb.single(cdag_diag(N, j - 2)), beta)
                        assert lhs == rhs
            # (2.5c): c^dag_{N,j} c_{N,k}
            for j in range(1, N):
                for k in range(1, N):
                    lhs = mul_lin(LinComb.single(cdag_diag(N, j)), LinComb.single(c_diag(N, k)), beta)
                    if j <= k - 1:
                        rhs = mul_lin(LinComb.single(c_diag(N + 2, k + 2)), LinComb.single(cdag_diag(N + 2, j)), beta)
                    elif j == k:
                        rhs = mul_lin(LinComb.single(c_diag(N + 2, j)), LinComb.single(cdag_diag(N + 2, j + 2)), beta)
                        rhs2 = mul_lin(LinComb.single(c_diag(N + 2, j + 2)), LinComb.single(cdag_diag(N + 2, j)), beta)
                        assert rhs == rhs2
                    else:
                        rhs = mul_lin(LinComb.single(c_diag(N + 2, k)), LinComb.single(cdag_diag(N + 2, j + 2)), beta)
                    assert lhs == rhs, f"(2.5c) failed N={N}, j={j}, k={k}"
            # (2.5d): c_{N,j} c^dag_{N,k}
            for j in range(1, N):
                for k in range(1, N):
                    lhs = mul_lin(LinComb.single(c_diag(N, j)), LinComb.single(cdag_diag(N, k)), beta)
                    if j <= k - 2:
                        rhs = mul_lin(LinComb.single(cdag_diag(N - 2, k - 2)), LinComb.single(c_diag(N - 2, j)), beta)
                    elif abs(j - k) == 1:
                        rhs = id_nm2
                    elif j == k:
                        rhs = id_nm2.scale(beta)
                    else:
                        rhs = mul_lin(LinComb.single(cdag_diag(N - 2, k)), LinComb.single(c_diag(N - 2, j - 2)), beta)
                    assert lhs == rhs
            # (2.5e): c_{N,0} c_{N+2,j} = c_{N,j-1} c_{N+2,0} for 2 <= j <= N
            for j in range(2, N + 1):
                lhs = mul_lin(LinComb.single(c_diag(N, 0)), LinComb.single(c_diag(N + 2, j)), beta)
                rhs = mul_lin(LinComb.single(c_diag(N, j - 1)), LinComb.single(c_diag(N + 2, 0)), beta)
                assert lhs == rhs
            # (2.5f): c^dag_{N+2,0} c^dag_{N,j} = c^dag_{N+2,j+1} c^dag_{N,0} for 1 <= j <= N-1
            for j in range(1, N):
                lhs = mul_lin(LinComb.single(cdag_diag(N + 2, 0)), LinComb.single(cdag_diag(N, j)), beta)
                rhs = mul_lin(LinComb.single(cdag_diag(N + 2, j + 1)), LinComb.single(cdag_diag(N, 0)), beta)
                assert lhs == rhs
            # (2.5g): c^dag_{N,0} c_{N,j} = c_{N+2,j+1} c^dag_{N+2,0} for 1 <= j <= N-1
            for j in range(1, N):
                lhs = mul_lin(LinComb.single(cdag_diag(N, 0)), LinComb.single(c_diag(N, j)), beta)
                rhs = mul_lin(LinComb.single(c_diag(N + 2, j + 1)), LinComb.single(cdag_diag(N + 2, 0)), beta)
                assert lhs == rhs
            # (2.5h): c_{N,0} c^dag_{N,j}
            for j in range(N):
                lhs = mul_lin(LinComb.single(c_diag(N, 0)), LinComb.single(cdag_diag(N, j)), beta)
                if j == 0:
                    rhs = id_nm2.scale(beta)
                elif j == 1:
                    rhs = mul_lin(LinComb.single(c_diag(N, N - 1)), LinComb.single(cdag_diag(N, 0)), beta)
                elif 2 <= j <= N - 2:
                    rhs = mul_lin(LinComb.single(cdag_diag(N - 2, j - 1)), LinComb.single(c_diag(N - 2, 0)), beta)
                else:  # j == N - 1
                    rhs = mul_lin(LinComb.single(c_diag(N, 1)), LinComb.single(cdag_diag(N, 0)), beta)
                assert lhs == rhs, f"(2.5h) failed N={N}, j={j}: {lhs} != {rhs}"
            # (2.5i): check N >= 3 vs N == 2!
            lhs1 = mul_lin(
                mul_lin(LinComb.single(c_diag(N, 1)), LinComb.single(cdag_diag(N, 0)), beta),
                mul_lin(LinComb.single(c_diag(N, 0)), LinComb.single(cdag_diag(N, 1)), beta),
                beta
            )
            lhs2 = mul_lin(
                mul_lin(LinComb.single(c_diag(N, 0)), LinComb.single(cdag_diag(N, 1)), beta),
                mul_lin(LinComb.single(c_diag(N, 1)), LinComb.single(cdag_diag(N, 0)), beta),
                beta
            )
            if N >= 3:
                assert lhs1 == id_nm2 and lhs2 == id_nm2
            else:
                # For N == 2, this is f^2, NOT id_0!
                assert lhs1 == lhs2
                assert lhs1 == LinComb.single(Diagram(0, 0, (), (), 2))

            # (2.11): Omega_N = c_{N+2,1} c^dag_{N+2,0} = c_{N+2,0} c^dag_{N+2,N+1}
            om_N = LinComb.single(omega_diag(N))
            assert om_N == mul_lin(LinComb.single(c_diag(N + 2, 1)), LinComb.single(cdag_diag(N + 2, 0)), beta)
            assert om_N == mul_lin(LinComb.single(c_diag(N + 2, 0)), LinComb.single(cdag_diag(N + 2, N + 1)), beta)

    print("ALL EPTL and L(N, N') diagram self-tests PASSED!")


if __name__ == "__main__":
    run_self_tests()
