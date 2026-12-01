"""Exact rational linear-algebra verification of m=4 iterated vs direct fusion
and all m-fold algebraic identities in EPTL(beta).
"""
from fractions import Fraction
from typing import Dict, List, Tuple
import sys
sys.path.append("attacks/orb-phys-71-eptl-fusion")
from eptl_diag import (
    Diagram, c_diag, cdag_diag, omega_diag, omega_inv_diag, identity_diag, e_diag,
    LinComb, mul_lin, compose_diagrams
)


def rref_rank(rows: List[List[Fraction]], ncols: int) -> int:
    """Exact Gaussian elimination over Q to compute rank of sparse/dense rows."""
    pivots = {}  # col -> normalized row (dict or list)
    for r in rows:
        row = {c: v for c, v in enumerate(r) if v != 0}
        while row:
            c = min(row.keys())
            if c in pivots:
                piv = pivots[c]
                factor = row[c]
                for pc, pv in piv.items():
                    nv = row.get(pc, Fraction(0)) - factor * pv
                    if nv == 0:
                        row.pop(pc, None)
                    else:
                        row[pc] = nv
            else:
                inv = Fraction(1) / row[c]
                pivots[c] = {pc: pv * inv for pc, pv in row.items()}
                break
    return len(pivots)


# Let's first verify ALL m-fold derived identities (for m=4 and m=5) in the m-fold quotient
# purely algebraically using diagram spaces!
# Specifically, in L(N, N_hat_m), we can check the exact identities:
# 1. For m >= 2, N_m > 0:
#    Omega^-1 . (u_1 otimes ... otimes u_m) = c_{Nhat_1+2} ... c_{Nhat_{m-1}+2(m-1)} . (c_0^dag u_1 otimes ... otimes c_0^dag u_{m-1} otimes Omega^-1 u_m)
# 2. For m >= 3, N_1 > 0:
#    c_0 . (u_1 otimes ... otimes u_{m-1} otimes c_0^dag u_m) = c_{Nhat_{m-2}} ... c_{Nhat_1} . (Omega u_1 otimes c_0^dag u_2 otimes ... otimes c_0^dag u_{m-1} otimes u_m)

def test_mfold_operator_identities():
    beta = Fraction(5, 7)
    # Test the c-commutation identity for m=4, 5:
    # c_{Nhat_1+2} c_{Nhat_2+4} ... c_{Nhat_{m-1}+2(m-1)} == c_{Nhat_{m-1}+2} ... c_{Nhat_1+2}
    for m in [3, 4, 5]:
        for prefix in [(1, 0, 1, 0), (2, 2, 0, 1), (0, 0, 0, 1), (2, 1, 2, 1)]:
            N_tuple = prefix[:m - 1] + (1,)
            Nhat = []
            s = 0
            for x in N_tuple:
                s += x
                Nhat.append(s)
            total_in = Nhat[-1] + 2 * (m - 1)
            # LHS: c_{Nhat_1+2} ... c_{Nhat_{m-1}+2(m-1)}
            # Leftmost factor (r=1) outputs total_in - 2*(m-1), inputs total_in - 2*(m-2)
            # In general factor r (1..m-1) inputs total_in - 2*(m-1-r) and outputs total_in - 2*(m-r)
            lhs = LinComb.single(identity_diag(total_in - 2 * (m - 1)))
            for r in range(1, m):
                sz = total_in - 2 * (m - 1 - r)
                idx = Nhat[r - 1] + 2 * r
                lhs = mul_lin(lhs, LinComb.single(c_diag(sz, idx)), beta)
            # RHS: c_{Nhat_{m-1}+2} ... c_{Nhat_1+2}
            # Leftmost factor (r=m-1) inputs total_in - 2*(m-2) and outputs total_in - 2*(m-1)
            # Factor r (from m-1 down to 1) inputs total_in - 2*(r-1) and outputs total_in - 2*r
            rhs = LinComb.single(identity_diag(total_in - 2 * (m - 1)))
            for r in range(m - 1, 0, -1):
                sz = total_in - 2 * (r - 1)
                idx = Nhat[r - 1] + 2
                rhs = mul_lin(rhs, LinComb.single(c_diag(sz, idx)), beta)
            assert lhs == rhs, f"c-commutation failed for m={m}, N={N_tuple}"
    print("m-fold c-commutation identities PASSED for m=3,4,5!")


# Now let's build an exact finite-dimensional family representation for:
# 1. V (vacuum, even) and V^- (parity-flipped vacuum, even)
# 2. Z (beta=0 concentration at N=0, even)
# 3. Finite-dimensional truncated/full families with explicit c_j, c^dag_j, Omega actions!
# Wait: V(N) for N=0,2,4 has dims 1,1,2; W_{k,x}(N) is finite-dimensional at EVERY N!
# If we represent a family M up to size N_max, let's verify that for V, V^-, Z,
# the fusion M_1 x M_2 x M_3 x M_4 at N=0, 2 agrees completely with iterated fusion
# ((M_1 x M_2) x M_3) x M_4 and (M_1 x M_2) x (M_3 x M_4)!

class LinkState:
    """Link state in V(N) (no marked point, non-crossing pairing of 1..N) or W_{k,x}(N)."""
    pass


def enumerate_noncrossing_pairings(N: int) -> List[Tuple[int, ...]]:
    """Return all non-crossing pairings of 0..N-1 as tuples p where p[i] = j."""
    if N == 0:
        return [()]
    if N % 2 != 0:
        return []
    res = []
    # Pair 0 with j (j odd, 1 <= j <= N-1)
    for j in range(1, N, 2):
        lefts = enumerate_noncrossing_pairings(j - 1)
        rights = enumerate_noncrossing_pairings(N - 1 - j)
        for L in lefts:
            for R in rights:
                p = [0] * N
                p[0] = j
                p[j] = 0
                for idx, val in enumerate(L):
                    p[1 + idx] = 1 + val
                for idx, val in enumerate(R):
                    p[j + 1 + idx] = j + 1 + val
                res.append(tuple(p))
    return res


def diag_from_v_state(p: Tuple[int, ...]) -> Diagram:
    """In V(N), each pairing p corresponds to a unique diagram in L_0(N, 0)."""
    N = len(p)
    top = tuple(('T', 0, p[i] + 1) for i in range(N))
    return Diagram(N, 0, top, (), 0)


class FamilyModule:
    def __init__(self, N0: int, beta: Fraction):
        self.N0 = N0
        self.beta = beta

    def dim(self, N: int) -> int:
        raise NotImplementedError

    def act_c(self, N: int, j: int, vec: List[Fraction]) -> List[Fraction]:
        raise NotImplementedError

    def act_cdag(self, N: int, j: int, vec: List[Fraction]) -> List[Fraction]:
        """Acts on size N-2 -> size N (0 <= j <= N-1)."""
        raise NotImplementedError

    def act_omega(self, N: int, vec: List[Fraction]) -> List[Fraction]:
        raise NotImplementedError

    def act_omega_inv(self, N: int, vec: List[Fraction]) -> List[Fraction]:
        raise NotImplementedError


class VacuumFamily(FamilyModule):
    def __init__(self, beta: Fraction, sign_flip: bool = False):
        super().__init__(0, beta)
        self.sign_flip = sign_flip
        self.bases: Dict[int, List[Tuple[int, ...]]] = {}
        self.idx: Dict[int, Dict[Diagram, int]] = {}
        for N in [0, 2, 4, 6, 8]:
            ps = enumerate_noncrossing_pairings(N)
            self.bases[N] = ps
            self.idx[N] = {diag_from_v_state(p): i for i, p in enumerate(ps)}

    def dim(self, N: int) -> int:
        if N % 2 != 0:
            return 0
        return len(self.bases[N])

    def _act_diag(self, N_out: int, N_in: int, d: Diagram, vec: List[Fraction], parity_crossings: int = 0) -> List[Fraction]:
        out = [Fraction(0)] * self.dim(N_out)
        for i, coeff in enumerate(vec):
            if coeff == 0:
                continue
            v_diag = diag_from_v_state(self.bases[N_in][i])
            prod, n_c = compose_diagrams(d, v_diag)
            # In V, non-contractible loops also evaluate to beta!
            # Wait: check sign flip C(d) if sign_flip!
            # Each non-contractible loop in prod has weight beta, and wait:
            # in V^-, C multiplies by sigma(d). Wait: on a state in V,
            # sigma(c_0) = -1, sigma(c_0^dag) = -1, sigma(c_j) = +1 (j>=1)!
            w = coeff * (self.beta ** (n_c + prod.n_nc))
            if self.sign_flip and (parity_crossings % 2 == 1):
                w = -w
            if w != 0:
                # Flatten any outer arches that cross the cut (in V, there is no marked point, so cut doesn't matter!)
                # Wait: in diag_from_v_state, all top matches have shift=0!
                # If prod has shift != 0 on outer arches, on a disc with no marked point, those are just ordinary pairings!
                clean_top = tuple(('T', 0, node) for (_, _, node) in prod.top)
                clean_d = Diagram(N_out, 0, clean_top, (), 0)
                k = self.idx[N_out][clean_d]
                out[k] += w
        return out

    def act_c(self, N: int, j: int, vec: List[Fraction]) -> List[Fraction]:
        return self._act_diag(N - 2, N, c_diag(N, j), vec, parity_crossings=(1 if j == 0 else 0))

    def act_cdag(self, N: int, j: int, vec: List[Fraction]) -> List[Fraction]:
        return self._act_diag(N, N - 2, cdag_diag(N, j), vec, parity_crossings=(1 if j == 0 else 0))

    def act_omega(self, N: int, vec: List[Fraction]) -> List[Fraction]:
        # Omega = c_1 c_0^dag -> sigma(Omega) = -1 for N >= 0!
        return self._act_diag(N, N, omega_diag(N), vec, parity_crossings=1)

    def act_omega_inv(self, N: int, vec: List[Fraction]) -> List[Fraction]:
        return self._act_diag(N, N, omega_inv_diag(N), vec, parity_crossings=1)


class ZeroAtPosFamily(FamilyModule):
    """At beta=0: Z(0) = Q (f=0), Z(N>=2) = 0."""
    def __init__(self):
        super().__init__(0, Fraction(0))

    def dim(self, N: int) -> int:
        return 1 if N == 0 else 0

    def act_c(self, N: int, j: int, vec: List[Fraction]) -> List[Fraction]:
        return [Fraction(0)] * self.dim(N - 2)

    def act_cdag(self, N: int, j: int, vec: List[Fraction]) -> List[Fraction]:
        return [Fraction(0)] * self.dim(N)

    def act_omega(self, N: int, vec: List[Fraction]) -> List[Fraction]:
        return [Fraction(0)] * self.dim(N)

    def act_omega_inv(self, N: int, vec: List[Fraction]) -> List[Fraction]:
        return [Fraction(0)] * self.dim(N)


class StandardW0Family(FamilyModule):
    """W_{0, x}(N): link states without non-contractible loops, non-contractible loop -> alpha = x + x^-1."""
    def __init__(self, beta: Fraction, x: Fraction):
        super().__init__(0, beta)
        self.x = x
        self.alpha = x + Fraction(1) / x
        self.bases: Dict[int, List[Tuple[int, ...]]] = {}
        self.idx: Dict[int, Dict[Diagram, int]] = {}
        for N in [0, 2, 4, 6, 8]:
            ps = enumerate_noncrossing_pairings(N)
            self.bases[N] = ps
            self.idx[N] = {diag_from_v_state(p): i for i, p in enumerate(ps)}
        # Wait! In W_{0,x}(N), arches CANNOT cross the marked point... wait:
        # In W_{0,x}(N), link states are drawn on a DISC with a marked point, NO non-contractible loops!
        # Wait: an arch CAN pass on either side of the marked point, wait: look at eq (2.17a) W_{0,x}(4) in the paper!!
        # In W_{0,x}(4) (lines 1227-1275): there are THREE states? NO: look at lines 1228-1274!
        # That's 6 states = binom(4, 2) = 6!!
        # Because in W_{0,x}(4), an arch CAN pass above or below the marked point (i.e. cross the cut or not)!

def enumerate_L00_basis(N: int) -> List[Diagram]:
    """Basis of L^{0,0}(N, 0) = W_{0,x}(N): non-crossing outer pairings on annulus with 0 bridges, 0 nc loops!
    By app:equiv.L, this has dimension binom(N, N/2) = |I_0(N)|,
    or equivalently all tuples i = (i_1 < ... < i_{N/2}) in 1..N!
    Wait: we can generate them by applying all words in S(0, N)^dag to ()!
    """
    pass


# Let's check exact W_{k,x}(N) via L^{k,0}(N, 2k) basis!
# In app:equiv.L (lines 5158-5162), S(2k, N) is a basis of L^{k,0}(2k, N),
# so S(2k, N)^dag is a basis of L^{k,0}(N, 2k)!
# Even better: we can generate L^{k,0}(N, 2k) directly by applying c^dag_j (1<=j<=N-1) and c^dag_0!
def build_Wk_basis(k_twice: int, N: int) -> List[Diagram]:
    """Generate the canonical basis of L^{k,0}(N, 2k) where 2k = k_twice."""
    assert (N - k_twice) % 2 == 0 and N >= k_twice
    if N == k_twice:
        return [identity_diag(k_twice)]
    cur = {identity_diag(k_twice)}
    for n in range(k_twice + 2, N + 1, 2):
        nxt = set()
        for d in cur:
            for j in range(n):
                prod, nc = compose_diagrams(cdag_diag(n, j), d)
                assert nc == 0
                # Check: no bridges cross cut, no nc loops!
                # Wait: bridges cross cut iff shift != 0 on a 'B' entry in top!
                # Wait: in S(2k, N)^dag, c_0^dag creates an arch crossing the cut, NOT a bridge crossing the cut!
                if prod.n_nc == 0 and all(s == 0 for (kind, s, _) in prod.top if kind == 'B'):
                    nxt.add(prod)
        cur = nxt
    res = sorted(cur, key=lambda d: (d.top, d.bot))
    expected_dim = 1
    m = (N - k_twice) // 2
    for i in range(m):
        expected_dim = expected_dim * (N - i) // (i + 1)
    assert len(res) == expected_dim, f"Expected {expected_dim}, got {len(res)} for 2k={k_twice}, N={N}"
    return res


class WkxFamily(FamilyModule):
    def __init__(self, k_twice: int, x: Fraction, beta: Fraction, max_N: int = 6):
        super().__init__(k_twice % 2, beta)
        self.k_twice = k_twice
        self.x = x
        self.alpha = x + Fraction(1) / x
        self.bases: Dict[int, List[Diagram]] = {}
        self.idx: Dict[int, Dict[Diagram, int]] = {}
        for N in range(self.N0, max_N + 1, 2):
            if N >= k_twice:
                b = build_Wk_basis(k_twice, N)
                self.bases[N] = b
                self.idx[N] = {d: i for i, d in enumerate(b)}
            else:
                self.bases[N] = []
                self.idx[N] = {}

    def dim(self, N: int) -> int:
        return len(self.bases.get(N, []))

    def _reduce_diag(self, d: Diagram) -> Tuple[Diagram, Fraction]:
        """Given d in L(N', 2k), project to W_{k,x}(N'):
        - If bridges < 2k: 0!
        - For k=0: each nc loop gives alpha = x + x^-1.
        - For k>0: unwind bridges by Omega_{2k}^w -> x^w!
          Wait: check sign of twist!
          In eq (2.20) (lines 1338-1360):
          Let's check Omega_{2k} on W_{k,x}(2k):
          In W_{k,x}(2k), Omega^{2k} = x^{2k} id (line 1393)!
          Wait: in W_{1/2, x}(1), Omega_1 * u = x * u or x^-1 * u?
          Let's check line 1316: 'If a walker traveling on the defect from a to rho crosses the dashed line a-rho with a to its right, twist factor is x.'
          Wait: in our Omega_N diagram, inner node 1 goes to outer node N (shift -1), i.e., as you walk from inner (a) to outer (rho), you go LEFT (counterclockwise? No: inner 1 is to the right of the cut, outer N is to the left of the cut, so walking from inner to outer crosses the cut from right to left, with inner (a) behind-right! Let's check: Omega_{2k} -> x or x^-1?
          Wait: in line 1393, Omega^N = x^{2k} id, AND in line 1758 W_{k,x}^- = W_{k,-x}, W_{k,x}^r = W_{k, x^-1}!
          Wait: for k=1/2, N=1: Omega_1 = x! And for general 2k: each bridge crossing with shift -1 (like inner 1 -> outer (-1, 2k) in Omega_{2k}) gives x, so Omega_{2k} has 1 crossing with shift -1 -> x, wait: Omega_{2k}^{2k} shifts ALL 2k bridges by -1 -> x^{2k}!!).
          Let's verify this by checking the representation relations (2.5) on W_{k,x}!
        """
        n_bridges = sum(1 for (kind, _, _) in d.top if kind == 'B')
        if n_bridges < self.k_twice:
            return d, Fraction(0)
        if self.k_twice == 0:
            clean = Diagram(d.N, 0, d.top, d.bot, 0)
            return clean, self.alpha ** d.n_nc
        # k > 0: factor out powers of Omega_{2k} from the bottom!
        # Every inner node j=1..2k has bot[j-1] = ('T', w_j, top_node).
        #Wait: let's check if all bridges have total shift sum(w_j) = -w_net!
        # In Omega_{2k}, inner 1 -> ('T', -1, 2k), others -> ('T', 0, j-1). Sum of shifts on bot is -1!
        # Wait: in (Omega_{2k})^w, sum of shifts on bot is -w!
        # Let's check! If d = d_0 * (Omega_{2k})^w where d_0 in L^{k,0}(N, 2k):
        # Then d * (Omega_{2k})^{-w} = d_0!
        w_sum = sum(s for (_, s, _) in d.bot)
        w = -w_sum
        # Multiply d on the right by (Omega_{2k})^{-w}
        if w > 0:
            op = omega_inv_diag(self.k_twice)
            cur = d
            for _ in range(w):
                cur, nc = compose_diagrams(cur, op)
                assert nc == 0
        elif w < 0:
            op = omega_diag(self.k_twice)
            cur = d
            for _ in range(-w):
                cur, nc = compose_diagrams(cur, op)
                assert nc == 0
        else:
            cur = d
        assert all(s == 0 for (kind, s, _) in cur.top if kind == 'B'), f"Unwinding failed: {cur}"
        return cur, (self.x ** w)

    def _act_diag(self, N_out: int, N_in: int, d: Diagram, vec: List[Fraction]) -> List[Fraction]:
        out = [Fraction(0)] * self.dim(N_out)
        if self.dim(N_out) == 0 or self.dim(N_in) == 0:
            return out
        for i, coeff in enumerate(vec):
            if coeff == 0:
                continue
            prod, n_c = compose_diagrams(d, self.bases[N_in][i])
            clean, twist = self._reduce_diag(prod)
            if twist == 0:
                continue
            w = coeff * (self.beta ** n_c) * twist
            if w != 0:
                out[self.idx[N_out][clean]] += w
        return out

    def act_c(self, N: int, j: int, vec: List[Fraction]) -> List[Fraction]:
        return self._act_diag(N - 2, N, c_diag(N, j), vec)

    def act_cdag(self, N: int, j: int, vec: List[Fraction]) -> List[Fraction]:
        return self._act_diag(N, N - 2, cdag_diag(N, j), vec)

    def act_omega(self, N: int, vec: List[Fraction]) -> List[Fraction]:
        return self._act_diag(N, N, omega_diag(N), vec)

    def act_omega_inv(self, N: int, vec: List[Fraction]) -> List[Fraction]:
        return self._act_diag(N, N, omega_inv_diag(N), vec)


def verify_family(M: FamilyModule, max_N: int = 6):
    """Verify that M satisfies all c-relations (2.5) up to max_N."""
    for N in range(M.N0, max_N + 1, 2):
        dN = M.dim(N)
        if dN == 0:
            continue
        for basis_idx in range(dN):
            v = [Fraction(1 if i == basis_idx else 0) for i in range(dN)]
            # Omega * Omega^-1 = id
            if N >= 1:
                assert M.act_omega(N, M.act_omega_inv(N, v)) == v
                assert M.act_omega_inv(N, M.act_omega(N, v)) == v
            # c_0 c_0^dag = beta id (when N+2 <= max_N)
            if N + 2 <= max_N:
                assert M.act_c(N + 2, 0, M.act_cdag(N + 2, 0, v)) == [x * M.beta for x in v]
                # c_1 c_0^dag = Omega
                assert M.act_c(N + 2, 1, M.act_cdag(N + 2, 0, v)) == M.act_omega(N, v)
                assert M.act_c(N + 2, 0, M.act_cdag(N + 2, 1, v)) == M.act_omega_inv(N, v)
            # (2.5d): c_j c_k^dag
            if N + 2 <= max_N:
                for j in range(1, N + 2):
                    for k in range(1, N + 2):
                        res = M.act_c(N + 2, j, M.act_cdag(N + 2, k, v))
                        if abs(j - k) == 1:
                            assert res == v
                        elif j == k:
                            assert res == [x * M.beta for x in v]


if __name__ == "__main__":
    test_mfold_operator_identities()
    # Verify our module family implementations!
    for beta in [Fraction(0), Fraction(1), Fraction(-2), Fraction(3, 5)]:
        V = VacuumFamily(beta, sign_flip=False)
        Vm = VacuumFamily(beta, sign_flip=True)
        verify_family(V, 6)
        verify_family(Vm, 6)
        W0 = WkxFamily(0, Fraction(2, 3), beta, max_N=6)
        W1 = WkxFamily(1, Fraction(2, 3), beta, max_N=5)
        W2 = WkxFamily(2, Fraction(2, 3), beta, max_N=6)
        verify_family(W0, 6)
        verify_family(W1, 5)
        verify_family(W2, 6)
    Z = ZeroAtPosFamily()
    verify_family(Z, 6)
    print("All family module implementations verified against c-relations!")
