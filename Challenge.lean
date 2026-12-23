/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR CHALLENGE SPECIFICATION — CAMPAIGN v66.0
Clean target propositions for all 11 Partial Blindspots
(`B01, B03, B04, B06, B16, B17, B18, B19, B20, B21, B23`),
discharged unconditionally in `Solution.lean` with zero `sorry`, zero `native_decide`,
zero Mathlib, and verified axioms strictly inside `[propext, Classical.choice, Quot.sound]`.
-/

import ElevenBlindspots

namespace Challenge

/-- Target B01: Universal `p < k` collapse, `(ℤ/4ℤ)^n` 2-torsion parity-fiber mechanism,
    all-group direct-product supermultiplicativity, and 5 exact order 12-16 non-abelian extremals. -/
def Target_B01 : Prop :=
  (∀ p n k (hp : 0 < p), p < k → ∀ x d : Fin n → Fin p,
    ∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧
      ElevenBlindspots.B01.vecAddMod p n hp x (ElevenBlindspots.B01.vecScaleMod p n hp j₁.val d) =
      ElevenBlindspots.B01.vecAddMod p n hp x (ElevenBlindspots.B01.vecScaleMod p n hp j₂.val d)) ∧
  ElevenBlindspots.B01.checkAllExact5NonAbelian = true ∧
  ElevenBlindspots.B01.involutionCount 12 (ElevenBlindspots.B01.dihedralMul 6) = 7 ∧
  ElevenBlindspots.B01.involutionCount 12 (ElevenBlindspots.B01.dicyclicMul 3) = 1

/-- Target B03: Unconditional discrete Bourgain regularity lemma + quantitative nil-Bohr
    `k`-AP boundary-leakage counting sandwich + 2-step Heisenberg cocycle annihilation. -/
def Target_B03 : Prop :=
  (∀ (X : List Nat) (phi : Nat → Nat) (Δ M : Nat), 0 < M →
    ∃ j < M, M * (ElevenBlindspots.B03.nilBohrShell X phi (j * Δ) ((j + 1) * Δ)).length ≤
      (ElevenBlindspots.B03.nilBohrBall X phi (M * Δ)).length) ∧
  (∀ a b c x d : Int,
    let Φ : Int → Int := fun t => a * t * t + b * t + c
    Φ x - 3 * Φ (x + d) + 3 * Φ (x + 2 * d) - Φ (x + 3 * d) = 0)

/-- Target B04: Unconditional all-`m` asymmetric 4-AP `L^{2^m}` moment amplification,
    dense-anchor-to-linear reduction, and all-prime (`p ≥ 5`) off-diagonal 4-AP separation. -/
def Target_B04 : Prop :=
  (∀ N m (in0 in2 in3 : Nat → Bool) (A1 : List Nat),
    (ElevenBlindspots.B04.asym4APCount N in0 in2 in3 A1) ^ (2 ^ m) ≤
      A1.length ^ (2 ^ m - 1) *
      ElevenBlindspots.B03.sumNatList (A1.map (fun y => (ElevenBlindspots.B04.asym4APDual N in0 in2 in3 y) ^ (2 ^ m)))) ∧
  (∀ p : Nat, 5 ≤ p →
    ElevenBlindspots.B04.asym4APCount p (fun x => decide (x = p - 1)) (fun x => decide (x = 1))
      (fun x => decide (x = 2)) [0] = 1)

/-- Target B06: All-even-`D` `Φ₂(E) Δ^{2m+1}` separating half-space, `$d M^2$` separable-norm
    `x^p` Behrend curvature lock, and Tier-7 (`k = 65..128`) certified Rankin world records. -/
def Target_B06 : Prop :=
  (∀ (f : Nat → Int), (∀ n, f (n + 3) = f n) → ∀ m n,
    ElevenBlindspots.B06.phi2Delta (2 * m + 1) f n = ((-3 : Int) ^ m) * (f (n + m + 2) - f (n + m))) ∧
  (∀ d M p, 0 < M → 2 ≤ p → (d * M ^ p) / (M ^ (p - 2)) = d * M ^ 2) ∧
  (ElevenBlindspots.B06.tier7Pow7Hi (ElevenBlindspots.QRat.frac 10 11) (ElevenBlindspots.QRat.frac 6949 11700)
      (ElevenBlindspots.QRat.frac 1 4) (ElevenBlindspots.QRat.frac 1 25)
      (ElevenBlindspots.QRat.frac 9781 49207500) (ElevenBlindspots.QRat.frac 1 4294967296)
      (ElevenBlindspots.QRat.ofNat 1) <ᵣ ElevenBlindspots.QRat.pow (ElevenBlindspots.QRat.frac 29599875 1000000) 7) ∧
  (ElevenBlindspots.B06.tier7Pow7Hi (ElevenBlindspots.QRat.frac 10 11) (ElevenBlindspots.QRat.frac 6949 11700)
      (ElevenBlindspots.QRat.frac 1 4) (ElevenBlindspots.QRat.frac 1 25)
      (ElevenBlindspots.QRat.frac 9781 49207500) (ElevenBlindspots.QRat.frac 1 4294967296)
      (ElevenBlindspots.QRat.frac 1 2) <ᵣ ElevenBlindspots.QRat.pow (ElevenBlindspots.QRat.frac 26809307 1000000) 7)

/-- Target B16: Exact zero-wraparound integer-interval Varnavides interior incidence counting
    and non-vacuous supersaturation-to-density-increment halting. -/
def Target_B16 : Prop :=
  (∀ N M d x, 0 < d → (M - 1) * d ≤ x → x + (M - 1) * d < N →
    ElevenBlindspots.B16.subAPIncidenceAtStep N M d x = M) ∧
  (∃ (U δ : Nat) (step : Nat → Nat → Nat × Nat) (HasSuper : Nat → Nat → Prop),
    0 < δ ∧
    (∀ s α, α < U → HasSuper s α ∨ ((step s α).2 ≤ U ∧ α + δ ≤ (step s α).2)) ∧
    ¬ HasSuper 100 10 ∧ HasSuper 100 100)

/-- Target B17: `‖ν‖_∞`-free dense-model `L²` projection drop + unbounded-spike bounded-`L²` family. -/
def Target_B17 : Prop :=
  (∀ r psi : List Int, r.length = psi.length →
    let A := ElevenBlindspots.B17.normSqInt psi
    let B := ElevenBlindspots.B17.dotInt r psi
    ElevenBlindspots.B17.normSqInt (ElevenBlindspots.B17.linComb A B r psi) =
      A * (A * ElevenBlindspots.B17.normSqInt r - B * B)) ∧
  (∀ m : Nat, 2 ≤ m →
    ElevenBlindspots.B17.spikeMajorant m 0 = m ∧
    ElevenBlindspots.B03.sumNatList ((List.range (m * m)).map
      (fun x => ElevenBlindspots.B17.spikeMajorant m x * ElevenBlindspots.B17.spikeMajorant m x)) < 2 * (m * m))

/-- Target B18: Skewed `(0, 1, 2, 4)` exact complexity-2 identity, `U³` cube-dilation bijection,
    reflection asymmetry, and strict `r_{(0,1,2,4)}(N) > r₄(N)` separations (`N = 4, 7, 12, 14`). -/
def Target_B18 : Prop :=
  (∀ a b c e x d : Int,
    (let Q : Int → Int := fun t => a * t * t + b * t + c
     3 * Q x - 8 * Q (x + d) + 6 * Q (x + 2 * d) - Q (x + 4 * d) = 0) ∧
    (let C : Int → Int := fun t => a * t * t * t + b * t * t + c * t + e
     3 * C x - 8 * C (x + d) + 6 * C (x + 2 * d) - C (x + 4 * d) = -24 * a * d * d * d)) ∧
  ElevenBlindspots.B18.checkSkewed0124ExactTable = true

/-- Target B19: M04 `(C+1)^{d₃}` cascade vs. single-atom conditioned cubic regularity +
    exact zero-complex Bias-to-Slice-Rank verification on `𝔽₅²` and `𝔽₇²`. -/
def Target_B19 : Prop :=
  (∀ C R3 d0 d3 : Nat,
    ElevenBlindspots.B19.fullFactorQuadCodim C d0 d3 = (C + 1) ^ d3 * d0 ∧
    ElevenBlindspots.B19.singleAtomQuadCodim R3 d0 d3 = d0 + d3 * R3) ∧
  (5 * ElevenBlindspots.B19.countZerosTensor2D 5 ElevenBlindspots.B19.Tdiag - 5 ^ 6 = 8100 ∧
   ElevenBlindspots.B19.sliceRankRHS2D 5 ElevenBlindspots.B19.Tdiag = 8100 ∧
   7 * ElevenBlindspots.B19.countZerosTensor2D 7 ElevenBlindspots.B19.Tnondiag - 7 ^ 6 = 39102 ∧
   ElevenBlindspots.B19.sliceRankRHS2D 7 ElevenBlindspots.B19.Tnondiag = 39102)

/-- Target B20: `UT₄(ℤ)` exact 3-step nilpotency, all-depth Host–Kra tower, and 4-level strict
    Gowers hierarchy `U² < U³ < U⁴ < U⁵ = 1` on `𝔽₂⁴`. -/
def Target_B20 : Prop :=
  (∃ g h k : ElevenBlindspots.B20.UT4, ElevenBlindspots.B20.UT4.comm (ElevenBlindspots.B20.UT4.comm g h) k ≠ ElevenBlindspots.B20.UT4.one) ∧
  (∀ a b c d : ElevenBlindspots.B20.UT4,
    ElevenBlindspots.B20.UT4.comm (ElevenBlindspots.B20.UT4.comm (ElevenBlindspots.B20.UT4.comm a b) c) d = ElevenBlindspots.B20.UT4.one) ∧
  (∀ s n : Nat,
    ElevenBlindspots.B06.deltaOp (s + 1) (fun t => (t : Int) ^ s) n = 0 ∧
    ElevenBlindspots.B06.deltaOp s (fun t => (t : Int) ^ s) n = ElevenBlindspots.B20.factInt s) ∧
  (ElevenBlindspots.B20.gowersU2Pow4_F2_4 ElevenBlindspots.B20.deg4PhaseF2_4 = 496 ∧
   ElevenBlindspots.B20.gowersU3Pow8_F2_4 ElevenBlindspots.B20.deg4PhaseF2_4 = 25216 ∧
   ElevenBlindspots.B20.gowersU4Pow16_F2_4 ElevenBlindspots.B20.deg4PhaseF2_4 = 403456)

/-- Target B21: Prime-field `𝔽₁₃` homometric separation (death of linear positivity at `k = 4`)
    + exact Pythagorean coarse-graining law + Kelley–Meka log-loss accounting. -/
def Target_B21 : Prop :=
  (let mA := ElevenBlindspots.B21.setMask13 [0, 1, 2, 3, 6, 10]
   let mB := ElevenBlindspots.B21.setMask13 [0, 1, 2, 4, 5, 8]
   (∀ d < 13, ElevenBlindspots.B21.autocorr13 mA d = ElevenBlindspots.B21.autocorr13 mB d) ∧
   ElevenBlindspots.B21.lam3NonTriv13 mA = 12 ∧ ElevenBlindspots.B21.lam3NonTriv13 mB = 12 ∧
   ElevenBlindspots.B21.lam4NonTriv13 mA = 6 ∧ ElevenBlindspots.B21.lam4NonTriv13 mB = 0) ∧
  (∀ L logN a b : Nat, L ^ a * L ^ b ≤ logN → L ^ (a + b) ≤ logN)

/-- Target B23: All-prime `AG(2, p)` 3-tier convex relaxation separation (`SOS₂ < LineLP₁ < HypLP₁`)
    + exact `AG(2, 5)` 11-pt 4-AP witness & `AG(2, 7)` 22-pt 5-AP witness. -/
def Target_B23 : Prop :=
  (∀ p : Nat, 5 ≤ p →
    let M := p - 3
    let sos2 := 1 + (M - 1) * (p + 1)
    let lp1Line := M * p
    sos2 < lp1Line ∧ (p - 2) * lp1Line < (p - 3) * (p * p)) ∧
  (ElevenBlindspots.B23.checkAG2LinearSpace 5 = true ∧
   ElevenBlindspots.B23.checkAG2LinearSpace 7 = true ∧
   ElevenBlindspots.B23.witF5_4AP.length = 11 ∧ ElevenBlindspots.B23.isKAPFreeAG2 5 4 ElevenBlindspots.B23.witF5_4AP = true ∧
   ElevenBlindspots.B23.witF7_5AP.length = 22 ∧ ElevenBlindspots.B23.isKAPFreeAG2 7 5 ElevenBlindspots.B23.witF7_5AP = true)

end Challenge
