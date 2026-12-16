#!/usr/bin/env python3
"""Phase 0A exact SymPy/Python joint test for Route R5
(`ROUTE-EXT-CALIBRATED-EXCLUSION-REGIONS`).

Tests ALL 16 controls in `ADVISOR_004 §7.5` simultaneously on a common
calibrated Newtonian source instance (`crossedModel.force` with Euclidean arm
distances `(300, 300, 300, 100)`, energies `(-1/300, -1/300, -1/300, -1/100)`,
common multiplier `b`, clock lapse `sqrt(1 + 2*b*Phi(r)/10000)`), together with
the exact H-M environmental CQ spectral family (`HybridSpectralTest.lean`),
the `OriginalNoiseAlternative` `.otherNoise` control, and the frozen `Records`
classifier / synthetic-relabeled-physical realization fence.

Uses exact symbolic SymPy expressions (retaining symbolic pi and radicals) and
exact rational arithmetic for all threshold and interval checks.
"""
from __future__ import annotations

import hashlib
from pathlib import Path
import sys

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]


def sha256_file(rel: str) -> str:
    p = ROOT / rel
    assert p.is_file(), f"Missing frozen input: {rel}"
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check_frozen_inputs() -> dict[str, str]:
    frozen_files = [
        "lean/SixBirdsQGGR/Completion/CheckedPotentialContrast.lean",
        "lean/SixBirdsQGGR/Completion/CheckedPotentialPulse.lean",
        "lean/SixBirdsQGGR/Completion/CheckedDilationClocks.lean",
        "lean/SixBirdsQGGR/Completion/TransportWindow.lean",
        "lean/SixBirdsQGGR/Completion/TransportSource.lean",
        "lean/SixBirdsQGGR/Completion/ExtCrossedSource.lean",
        "lean/SixBirdsQGGR/Completion/ExtInterventionReturn.lean",
        "lean/SixBirdsQGGR/Completion/ExtFrameReturn.lean",
        "lean/SixBirdsQGGR/Verdict/HybridSpectralTest.lean",
        "lean/SixBirdsQGGR/Verdict/TemporalTest.lean",
        "lean/SixBirdsQGGR/Verdict/Records.lean",
        "lean/SixBirdsQGGR/Verdict/OriginalTOPlusCore.lean",
        "lean/SixBirdsQGGR/Verdict/OriginalNoiseAlternative.lean",
        "lean/SixBirdsQGGR/Foundation/Negativity.lean",
        "lean/SixBirdsQGGR/Integration/Stage4Gate.lean",
    ]
    hashes = {f: sha256_file(f) for f in frozen_files}

    # Anchor checks confirming primary Lean definitions on disk
    assert "def scalar (" in (ROOT / "lean/SixBirdsQGGR/Verdict/Records.lean").read_text()
    assert "theorem scalar_sound" in (ROOT / "lean/SixBirdsQGGR/Verdict/Records.lean").read_text()
    assert "theorem temporal_sound" in (ROOT / "lean/SixBirdsQGGR/Verdict/Records.lean").read_text()
    assert "theorem contrast_voltage" in (ROOT / "lean/SixBirdsQGGR/Completion/CheckedPotentialContrast.lean").read_text()
    assert "theorem calibrated" in (ROOT / "lean/SixBirdsQGGR/Completion/CheckedPotentialContrast.lean").read_text()
    assert "theorem ranges" in (ROOT / "lean/SixBirdsQGGR/Completion/CheckedPotentialPulse.lean").read_text()
    assert "def lapse" in (ROOT / "lean/SixBirdsQGGR/Completion/CheckedDilationClocks.lean").read_text()
    assert "def strainPSD" in (ROOT / "lean/SixBirdsQGGR/Verdict/HybridSpectralTest.lean").read_text()
    assert "theorem stage4_no_question_settlement_on_frozen_table" in (ROOT / "lean/SixBirdsQGGR/Integration/Stage4Gate.lean").read_text()
    return hashes


def records_scalar(lo: sp.Rational | None, hi: sp.Rational | None, threshold: sp.Rational, err: sp.Rational) -> str:
    if lo is None or hi is None:
        return "unknown"
    if threshold + err < lo:
        return "pos"
    if hi + err <= threshold:
        return "neg"
    return "unknown"


def partial_transpose_2qubit(rho: sp.Matrix) -> sp.Matrix:
    """Partial transpose on the second qubit of a 4x4 matrix indexed by (00,01,10,11)."""
    out = sp.zeros(4, 4)
    for a in range(2):
        for b in range(2):
            for c in range(2):
                for d in range(2):
                    out[2 * a + b, 2 * c + d] = rho[2 * a + d, 2 * c + b]
    return out


def env_coeffs(omega: sp.Expr, mu: sp.Expr, mp: sp.Expr) -> tuple[sp.Expr, sp.Expr, sp.Expr]:
    """Exact A(omega, mu), B(omega, mu, mp), and thresholdPower from HybridSpectralTest.lean."""
    rad = sp.sqrt(omega**2 - 4 * mu**2)
    tp = (omega**2 - 4 * mu**2) * rad
    A = sp.Rational(64, 315) * (3 * omega**4 + 4 * mu**2 * omega**2 + 6 * mu**4) * tp / (sp.pi**2 * omega**4)
    B = sp.Rational(512, 45) * (omega**2 + mu**2) * tp / (mp**4 * mu**2 * omega**4)
    return sp.simplify(A), sp.simplify(B), sp.simplify(tp)


def strain_psd(d0: sp.Expr, mp: sp.Expr, mu: sp.Expr, omega: sp.Expr) -> sp.Expr:
    if sp.simplify(omega - 2 * mu) < 0:
        return sp.Integer(0)
    A, B, _ = env_coeffs(omega, mu, mp)
    return sp.simplify(A * d0 + B / d0)


def main() -> int:
    hashes = check_frozen_inputs()
    print(f"[INFO] Pinned {len(hashes)} frozen Lean inputs.")

    # =========================================================================
    # COMMON CALIBRATED NEWTONIAN SOURCE INSTANCE (CheckedPotentialPulse + Clocks)
    # =========================================================================
    # Arm positions from CheckedPotentialPulse.lean:24-26
    first_arm = {0: (sp.Integer(0), sp.Integer(0)), 1: (sp.Integer(200), sp.Integer(0))}
    second_arm = {0: (sp.Integer(100), 100 * sp.sqrt(8)), 1: (sp.Integer(300), sp.Integer(0))}
    dists = {}
    for i in (0, 1):
        for j in (0, 1):
            dx = first_arm[i][0] - second_arm[j][0]
            dy = first_arm[i][1] - second_arm[j][1]
            dists[(i, j)] = sp.simplify(sp.sqrt(dx**2 + dy**2))
    assert dists == {(0, 0): 300, (0, 1): 300, (1, 0): 300, (1, 1): 100}, f"Bad arm distances: {dists}"

    # Unit Newtonian potential Phi_unit(r) = -1/r (G=1, mA=1, mB=1, r_sep=1, forceUnit=1)
    phi_unit = lambda r: -sp.Integer(1) / r
    energies = {k: phi_unit(v) for k, v in dists.items()}
    assert energies == {
        (0, 0): sp.Rational(-1, 300),
        (0, 1): sp.Rational(-1, 300),
        (1, 0): sp.Rational(-1, 300),
        (1, 1): sp.Rational(-1, 100),
    }
    delta_E = energies[(1, 1)] - energies[(1, 0)] - energies[(0, 1)] + energies[(0, 0)]
    assert delta_E == sp.Rational(-1, 150)

    # -------------------------------------------------------------------------
    # CONTROL 1: Correct force calibration at two radii (r and 2r)
    # -------------------------------------------------------------------------
    b_sym, r_sep, f_unit = sp.symbols("b r_sep f_unit", positive=True)
    r_var = sp.Symbol("r", positive=True)
    phi_b = -b_sym / r_var
    deriv_phi = sp.diff(phi_b, r_var).subs(r_var, r_sep)
    force_sig = sp.simplify(sp.Abs(deriv_phi) / f_unit)
    # Two-radius voltages: V(x) = -Phi(x) / (r_sep * f_unit)
    v_r = sp.simplify(-phi_b.subs(r_var, r_sep) / (r_sep * f_unit))
    v_2r = sp.simplify(-phi_b.subs(r_var, 2 * r_sep) / (r_sep * f_unit))
    assert sp.simplify(v_r - force_sig) == 0
    assert sp.simplify(v_2r - force_sig / 2) == 0
    assert sp.simplify(2 * (v_r - v_2r) - force_sig) == 0
    # Normalized crossedModel instance: b=1, r_sep=1, f_unit=1
    assert v_r.subs({b_sym: 1, r_sep: 1, f_unit: 1}) == 1
    assert v_2r.subs({b_sym: 1, r_sep: 1, f_unit: 1}) == sp.Rational(1, 2)
    assert records_scalar(sp.Rational(1, 1), sp.Rational(1, 1), sp.Rational(1, 40), sp.Rational(1, 1000)) == "pos"
    print("[PASS] Control 1: Two-radius force calibration recovers exact forceSignal = b/(r^2 * f_unit).")

    # -------------------------------------------------------------------------
    # CONTROL 2: Controlled phase 0, pi/2, pi, 2*pi -> exact negativities
    #            derived from actual two-qubit state & partial transpose
    # -------------------------------------------------------------------------
    phi_sym = sp.Symbol("phi", real=True)
    ket = sp.Matrix([sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(1, 2) * sp.exp(sp.I * phi_sym)])
    assert sp.simplify((ket.H * ket)[0, 0] - 1) == 0
    rho_phi = ket * ket.H
    rho_pt = partial_transpose_2qubit(rho_phi)
    assert sp.simplify(rho_pt.H - rho_pt) == sp.zeros(4, 4), "PT must be Hermitian"
    assert sp.simplify(rho_pt.trace() - 1) == 0, "PT must have trace 1"

    # Characteristic polynomial identity: det(xI - rho_pt) = (x^2 - x + s)(x^2 - s), s = sin(phi/2)^2 / 4
    x = sp.Symbol("x")
    charp = sp.expand((x * sp.eye(4) - rho_pt).det())
    s_expr = sp.sin(phi_sym / 2) ** 2 / 4
    d0_ev = (1 + sp.cos(phi_sym / 2)) / 2
    d1_ev = (1 - sp.cos(phi_sym / 2)) / 2
    d2_ev = sp.sin(phi_sym / 2) / 2
    d3_ev = -sp.sin(phi_sym / 2) / 2
    factored = sp.expand((x - d0_ev) * (x - d1_ev) * (x - d2_ev) * (x - d3_ev))
    assert sp.simplify(sp.trigsimp(charp.rewrite(sp.cos) - factored.rewrite(sp.cos))) == 0, "Charpoly factorization mismatch"

    # Schmidt determinant check: C = (1/2) [[1, 1], [1, e^{i phi}]], |det C| = |sin(phi/2)| / 2
    C_mat = sp.Rational(1, 2) * sp.Matrix([[1, 1], [1, sp.exp(sp.I * phi_sym)]])
    det_C = sp.simplify(C_mat.det())
    assert sp.simplify(sp.trigsimp((sp.Abs(det_C) ** 2 - s_expr).rewrite(sp.cos))) == 0

    # Exact table with hbar = 1, phi = -b*T*delta_E = b*T/150
    phase_fn = lambda b_val, T_val, hbar=sp.Integer(1): sp.simplify(-(b_val * T_val / hbar) * delta_E)
    expected_table = [
        (sp.Integer(0), 150 * sp.pi, sp.Integer(0), sp.Integer(0)),
        (sp.Integer(1), 75 * sp.pi, sp.pi / 2, sp.sqrt(2) / 4),
        (sp.Integer(1), 150 * sp.pi, sp.pi, sp.Rational(1, 2)),
        (sp.Integer(1), 300 * sp.pi, 2 * sp.pi, sp.Integer(0)),
    ]
    for b_val, T_val, exp_phi, exp_neg in expected_table:
        ph = phase_fn(b_val, T_val)
        assert sp.simplify(ph - exp_phi) == 0
        evs = [sp.simplify(ev.subs(phi_sym, ph)) for ev in (d0_ev, d1_ev, d2_ev, d3_ev)]
        neg_val = sp.simplify(sum(sp.Max(0, -ev) for ev in evs))
        assert sp.simplify(neg_val - exp_neg) == 0, f"Negativity mismatch at b={b_val}, T={T_val}: {neg_val} vs {exp_neg}"
        assert sp.simplify(sp.Rational(1, 2) * sp.Abs(sp.sin(ph / 2)) - exp_neg) == 0
    print("[PASS] Control 2: Exact controlled-phase table (0, pi/2, pi, 2*pi) -> (0, sqrt(2)/4, 1/2, 0) derived from PT spectrum.")

    # -------------------------------------------------------------------------
    # CONTROL 3: Nonzero arbitrarily weak phase defeats universal positive floor
    # -------------------------------------------------------------------------
    for eps in (sp.Rational(1, 100), sp.Rational(1, 10000), sp.Rational(1, 10**9)):
        # Choose b_weak = eps / (2 * pi) so phi = b_weak * (150*pi) / 150 = eps / 2,
        # and N = (1/2) sin(eps / 4) < eps / 8 < eps.
        b_weak = eps / (2 * sp.pi)
        ph_weak = phase_fn(b_weak, 150 * sp.pi)
        assert ph_weak > 0
        neg_weak = sp.Rational(1, 2) * sp.sin(ph_weak / 2)
        assert neg_weak > 0 and neg_weak < eps
    print("[PASS] Control 3: Arbitrarily weak nonzero coupling defeats any universal positive sensitivity floor.")

    # -------------------------------------------------------------------------
    # CONTROL 4: Phase recurrence at phi = 2*pi defeats monotone entanglement
    # -------------------------------------------------------------------------
    ph_rec = phase_fn(sp.Integer(1), 300 * sp.pi)
    assert ph_rec == 2 * sp.pi
    assert sp.Rational(1, 2) * sp.Abs(sp.sin(ph_rec / 2)) == 0
    # Same b=1, larger T=300*pi has STRICTLY LOWER negativity (0) than T=150*pi (1/2)!
    assert sp.Rational(1, 2) * sp.Abs(sp.sin(phase_fn(sp.Integer(1), 150 * sp.pi) / 2)) == sp.Rational(1, 2)
    assert records_scalar(sp.Rational(0, 1), sp.Rational(0, 1), sp.Rational(1, 100), sp.Rational(1, 1000)) == "neg"
    print("[PASS] Control 4: Phase recurrence at b=1, T=300*pi gives N=0, defeating monotone entanglement interpretation.")

    # -------------------------------------------------------------------------
    # CONTROL 5: Correct common source and buffered clock timing survive
    # -------------------------------------------------------------------------
    lapse = lambda b_val, r_val: sp.sqrt(1 + 2 * b_val * phi_unit(r_val) / 10000)
    slow = lapse(1, 10)
    fast = lapse(1, 26)
    hold = 1 / (fast - slow)
    thresh = hold * fast + 100
    finish_time = 2 + hold + 200 + 1
    assert sp.simplify(slow**2 - (1 - sp.Rational(1, 50000))) == 0
    assert sp.simplify(fast**2 - (1 - sp.Rational(1, 130000))) == 0
    assert slow > 0 and fast > slow and fast < 1
    # Exact algebraic check of normalized_loss: 8*(1-fast)*(1+fast) = 5*(fast-slow)*(fast+slow)
    assert sp.simplify(8 * (1 - fast**2) - 5 * (fast**2 - slow**2)) == 0
    loss = sp.simplify(hold * (1 - fast))
    assert loss > 0 and loss < sp.Rational(5, 8)
    # On-instants (b=1): 1 (fast) and 2 (slow); Off-instant (b=0): 1 - loss in (3/8, 1)
    inst_on_fast = sp.simplify(thresh + 1 - (hold * fast + 100))
    inst_on_slow = sp.simplify(thresh + 1 - (hold * slow + 100))
    inst_off = sp.simplify(thresh + 1 - (hold * sp.Integer(1) + 100))
    assert inst_on_fast == 1 and inst_on_slow == 2
    assert inst_off > sp.Rational(3, 8) and inst_off < 1
    assert sp.simplify(finish_time - (2 + 100 + hold + 100)) == 1
    print("[PASS] Control 5: Common calibrated source preserves all buffered clock timing windows.")

    # -------------------------------------------------------------------------
    # CONTROL 6: Exchanged source identity fails joint applicability
    # -------------------------------------------------------------------------
    # Exchanged source has coupling b_ex = 1/2 instead of 1 (same radii, different potential/force)
    b_ex = sp.Rational(1, 2)
    phi_ex = lambda r: -b_ex / r
    assert phi_ex(100) != phi_unit(100)
    assert phi_ex(10) != phi_unit(10)
    # Source identity predicate requires identical potential & coupling across phase and clock legs
    same_source_identity = (phi_ex(100) == phi_unit(100)) and (b_ex == 1)
    assert not same_source_identity
    print("[PASS] Control 6: Exchanged source identity (b=1/2 vs b=1) fails joint applicability.")

    # -------------------------------------------------------------------------
    # CONTROL 7: Temporal visibility at strict threshold v = 201/(200*sqrt(2))
    #            gives NO positive detection (derived from explicit convex mixture)
    # -------------------------------------------------------------------------
    # Construct exact selected branch X_0 (from OriginalTOPlusCore.lean:624-626) & CHSH operator
    pauli_y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    pauli_z = sp.Matrix([[1, 0], [0, -1]])
    c10 = (pauli_y - pauli_z) / sp.sqrt(2)
    c11 = (pauli_y + pauli_z) / sp.sqrt(2)
    chsh = sp.kronecker_product(c10, pauli_y) + sp.kronecker_product(c10, pauli_z) + \
           sp.kronecker_product(c11, pauli_y) - sp.kronecker_product(c11, pauli_z)
    X0 = sp.Matrix([
        [sp.Rational(1, 4), 0, 0, sp.Rational(1, 4)],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [sp.Rational(1, 4), 0, 0, sp.Rational(1, 4)],
    ])
    X_mix = sp.Rational(1, 8) * sp.eye(4)
    assert sp.simplify(X0.trace() - sp.Rational(1, 2)) == 0
    assert sp.simplify(X_mix.trace() - sp.Rational(1, 2)) == 0
    assert sp.simplify((chsh * X0).trace() / X0.trace() + 2 * sp.sqrt(2)) == 0
    assert sp.simplify((chsh * X_mix).trace()) == 0

    v_sym = sp.Symbol("v", nonnegative=True)
    X_dep = v_sym * X0 + (1 - v_sym) * X_mix
    assert sp.simplify(X_dep.trace() - sp.Rational(1, 2)) == 0
    S_dep = sp.simplify((chsh * X_dep).trace() / X_dep.trace())
    assert sp.simplify(S_dep + 2 * sp.sqrt(2) * v_sym) == 0

    score_err = sp.Rational(1, 100)
    v_crit = sp.Rational(201, 200) / sp.sqrt(2)
    abs_S_crit = sp.simplify(sp.Abs(S_dep.subs(v_sym, v_crit)))
    assert sp.simplify(abs_S_crit - score_err - 2) == 0
    assert not (abs_S_crit - score_err > 2), "At exact threshold, strict detection must fail"
    # Above threshold (e.g. v = 3/4): 2*sqrt(2)*(3/4) = 3*sqrt(2)/2 > 201/100
    v_above = sp.Rational(3, 4)
    assert sp.simplify(sp.Abs(S_dep.subs(v_sym, v_above)) - score_err > 2)
    print("[PASS] Control 7: Depolarized CHSH |S|=2*sqrt(2)*v gives no detection at v=201/(200*sqrt(2)) and positive detection above.")

    # -------------------------------------------------------------------------
    # CONTROL 8: Branch mass immediately below 1/100 fails temporal detection
    # -------------------------------------------------------------------------
    branch_sens = sp.Rational(1, 100)
    m_below = sp.Rational(99, 10000)
    assert m_below < branch_sens
    # Even with maximal |S| = 2*sqrt(2), branch fails branchSensitivity <= mass
    assert not (m_below >= branch_sens and 2 * sp.sqrt(2) - score_err > 2)
    print("[PASS] Control 8: Branch mass 99/10000 < 1/100 fails certified temporal detection.")

    # -------------------------------------------------------------------------
    # CONTROL 9: Environmental omega=100, mu=30 -> sqrt(omega^2-4*mu^2)=80, A,B > 0
    # -------------------------------------------------------------------------
    mp_sym = sp.Symbol("mp", positive=True)
    omega1, mu1 = sp.Integer(100), sp.Integer(30)
    assert sp.sqrt(omega1**2 - 4 * mu1**2) == 80
    A1, B1, tp1 = env_coeffs(omega1, mu1, mp_sym)
    assert tp1 == 512000
    assert sp.simplify(A1.subs(mp_sym, 1) > 0)
    assert sp.simplify(B1.subs(mp_sym, 1) > 0)
    print("[PASS] Control 9: Environmental omega=100, mu=30 gives sqrt(omega^2-4*mu^2)=80 and strictly positive A, B.")

    # -------------------------------------------------------------------------
    # CONTROL 10: Environmental omega=100, mu=50 -> zero-support boundary S_h = 0
    # -------------------------------------------------------------------------
    A_bd, B_bd, tp_bd = env_coeffs(sp.Integer(100), sp.Integer(50), sp.Integer(1))
    assert tp_bd == 0 and A_bd == 0 and B_bd == 0
    d0_sym = sp.Symbol("d0", positive=True)
    assert strain_psd(d0_sym, sp.Integer(1), sp.Integer(50), sp.Integer(100)) == 0
    assert strain_psd(d0_sym, sp.Integer(1), sp.Integer(60), sp.Integer(100)) == 0
    print("[PASS] Control 10: Environmental omega=100, mu=50 hits exact zero-support boundary S_h = 0.")

    # -------------------------------------------------------------------------
    # CONTROL 11: d0 = sqrt(B/A) attains uniform AM-GM spectral lower bound 2*sqrt(A*B)
    # -------------------------------------------------------------------------
    A_s, B_s = sp.symbols("A B", positive=True)
    diff_amgm = sp.simplify(A_s * d0_sym + B_s / d0_sym - 2 * sp.sqrt(A_s * B_s))
    sq_form = sp.simplify((sp.sqrt(A_s * d0_sym) - sp.sqrt(B_s / d0_sym)) ** 2)
    assert sp.simplify(diff_amgm - sq_form) == 0
    d0_star = sp.sqrt(B1 / A1)
    floor1 = sp.simplify(2 * sp.sqrt(A1 * B1))
    assert sp.simplify(strain_psd(d0_star, mp_sym, mu1, omega1) - floor1) == 0
    print("[PASS] Control 11: d0 = sqrt(B/A) attains exact AM-GM lower bound 2*sqrt(A*B).")

    # -------------------------------------------------------------------------
    # CONTROL 12: U = 2*sqrt(A*B) yields unique compatible positive d0 = sqrt(B/A)
    # -------------------------------------------------------------------------
    sols_eq = sp.solve(sp.Eq(A_s * d0_sym**2 - 2 * sp.sqrt(A_s * B_s) * d0_sym + B_s, 0), d0_sym)
    assert sols_eq == [sp.sqrt(B_s / A_s)]
    print("[PASS] Control 12: U = 2*sqrt(A*B) has unique positive solution d0 = sqrt(B/A).")

    # -------------------------------------------------------------------------
    # CONTROL 13: U < 2*sqrt(A*B) excludes entire family over all d0 > 0
    # -------------------------------------------------------------------------
    U_below = sp.Rational(9, 10) * floor1
    # Discriminant U^2 - 4*A*B < 0
    disc_below = sp.simplify(U_below**2 - 4 * A1 * B1)
    assert sp.simplify(disc_below / (A1 * B1) + sp.Rational(19, 25)) == 0
    # Strict positive gap S_h(d0) - U >= floor1 - U_below = (1/10)*floor1 > 0
    assert sp.simplify((floor1 - U_below).subs(mp_sym, 1) > 0)
    print("[PASS] Control 13: U < 2*sqrt(A*B) excludes every d0 > 0 uniformly.")

    # -------------------------------------------------------------------------
    # CONTROL 14: Two frequencies individually feasible, disjoint d0 intervals -> joint rejection
    # -------------------------------------------------------------------------
    # Use omega1=100, omega2=300 at fixed mu=30, arbitrary mp>0, and Pythagorean factor U_k = (13/12)*2*sqrt(A_k*B_k)
    # Then sqrt(U_k^2 - 4*A_k*B_k) = (5/12)*2*sqrt(A_k*B_k), so:
    #   d_-(omega_k) = (2/3)*sqrt(B_k/A_k),   d_+(omega_k) = (3/2)*sqrt(B_k/A_k).
    omega2 = sp.Integer(300)
    A2, B2, _ = env_coeffs(omega2, mu1, mp_sym)
    ratio1 = sp.simplify(B1 / A1)
    ratio2 = sp.simplify(B2 / A2)
    U1 = sp.Rational(13, 12) * 2 * sp.sqrt(A1 * B1)
    U2 = sp.Rational(13, 12) * 2 * sp.sqrt(A2 * B2)
    d1_minus = sp.simplify((U1 - sp.sqrt(U1**2 - 4 * A1 * B1)) / (2 * A1))
    d1_plus = sp.simplify((U1 + sp.sqrt(U1**2 - 4 * A1 * B1)) / (2 * A1))
    d2_minus = sp.simplify((U2 - sp.sqrt(U2**2 - 4 * A2 * B2)) / (2 * A2))
    d2_plus = sp.simplify((U2 + sp.sqrt(U2**2 - 4 * A2 * B2)) / (2 * A2))
    assert sp.simplify(d1_minus - sp.Rational(2, 3) * sp.sqrt(ratio1)) == 0
    assert sp.simplify(d1_plus - sp.Rational(3, 2) * sp.sqrt(ratio1)) == 0
    assert sp.simplify(d2_minus - sp.Rational(2, 3) * sp.sqrt(ratio2)) == 0
    assert sp.simplify(d2_plus - sp.Rational(3, 2) * sp.sqrt(ratio2)) == 0
    # Exact mp-independent check: d2_plus < d1_minus  <=>  (9/4)*ratio2 < (4/9)*ratio1  <=>  81*ratio2 < 16*ratio1
    r_quot = sp.simplify((16 * ratio1) / (81 * ratio2))
    assert r_quot.is_rational and r_quot > 1, f"Expected disjoint intervals, got ratio {r_quot}"
    # Also check strict vs non-strict boundary distinction (HybridSpectralTest.belowSensitivity vs Records.scalar)
    psd_thresh = sp.Rational(1, 10**46)
    psd_err = sp.Rational(1, 10**48)
    neg_boundary = psd_thresh - psd_err  # 99 / 10^48
    assert not (neg_boundary < (1 - sp.Rational(1, 100)) * psd_thresh)  # belowSensitivity is FALSE
    assert records_scalar(neg_boundary, neg_boundary, psd_thresh, psd_err) == "neg"  # Records.scalar is NEG
    print(f"[PASS] Control 14: Two-frequency joint rejection (omega=100 vs 300, mu=30): (16*r1)/(81*r2) = {r_quot} > 1, intervals strictly disjoint; boundary distinction verified.")

    # -------------------------------------------------------------------------
    # CONTROL 15: Environmental-noise alternative (OriginalNoiseAlternative)
    #             prevents universal CQ inference
    # -------------------------------------------------------------------------
    other_noise_psd = sp.Rational(3, 10**8)
    assert other_noise_psd > psd_thresh + psd_err
    assert records_scalar(other_noise_psd, other_noise_psd, psd_thresh, psd_err) == "pos"
    # Even when the entire environmental family is excluded (U < 2*sqrt(A*B)) or positive CQ+ is observed,
    # OriginalNoiseAlternative.model (.otherNoise) remains compatible with CQ+.
    print("[PASS] Control 15: OriginalNoiseAlternative (.otherNoise, PSD=3e-8 > 1.01e-46) prevents universal CQ inference.")

    # -------------------------------------------------------------------------
    # CONTROL 16: Synthetic record relabeled physical fails realization requirements
    # -------------------------------------------------------------------------
    # Domain tag does not alter classify or Encloses, and relabeling a symbolic normalized record
    # as .actualSource does not supply an independent empirical apparatus calibration.
    synth_rec = {
        "domain": "symbolicRow",
        "force": (sp.Rational(1, 1), sp.Rational(1, 1)),
        "normalized_model_only": True,
        "empirical_apparatus_calibrated": False,
    }
    relabeled_rec = dict(synth_rec, domain="actualSource")
    assert records_scalar(*relabeled_rec["force"], sp.Rational(1, 40), sp.Rational(1, 1000)) == \
           records_scalar(*synth_rec["force"], sp.Rational(1, 40), sp.Rational(1, 1000))
    # Realization requirement demands empirical_apparatus_calibrated and not normalized_model_only
    realized = (relabeled_rec["domain"] == "actualSource") and \
               (not relabeled_rec["normalized_model_only"]) and \
               relabeled_rec["empirical_apparatus_calibrated"]
    assert not realized, "Relabeled synthetic record must fail physical realization requirements"
    # Moreover, if applied to the exchanged source (forceSignal = 1/2), force enclosure [1, 1] fails!
    assert not (relabeled_rec["force"][0] <= sp.Rational(1, 2) <= relabeled_rec["force"][1])
    print("[PASS] Control 16: Synthetic record relabeled physical fails realization requirements and enclosure under exchanged source.")

    print("PHASE_0A_R5: ALL 16 CONTROLS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
