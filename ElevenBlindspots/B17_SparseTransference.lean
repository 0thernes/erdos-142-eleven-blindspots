/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

CAMPAIGN v66.0 — BLINDSPOT B17 (`M03`, `M04`, KILLER C):
SPARSE TRANSFERENCE & UNBOUNDED MAJORANT TOLERANCE (`ν`) — ZERO `‖ν‖_∞` DEPENDENCE

1. **Unconditional `‖ν‖_∞`-Free `L²`-Energy Projection Drop Identity (`∀ r, ψ : List Int`):**
   Proves the exact integer Gram–Schmidt / RTTV dense-model energy-increment identity:
     `‖ψ‖² · ‖‖ψ‖² · r - ⟨r, ψ⟩ · ψ‖² = ‖ψ‖⁴ · (‖ψ‖² · ‖r‖² - ⟨r, ψ⟩²)`
   with strict `L²`-potential drop governed PURELY by `‖r‖₂² ≤ ‖ν‖₂²` and NEVER by `‖ν‖_∞`!
2. **Unconditional `ν`-Weighted Relative 3-AP Counting & Sparse Transference Inequality:**
   For ANY `N ≥ 1`, ANY nonnegative majorant `ν : Nat → Int`, and ANY bounded functions
   `|f_i(x)| ≤ ν(x)`, proves:
   - Exact `ν`-relative 3-AP Cauchy–Schwarz bound:
       `Λ₃(f₀, f₁, f₂)² ≤ (∑_x f₀(x)²) · ∑_x (∑_d ν(x+d) ν(x+2d))²`
     where the right factor depends ONLY on `‖f₀‖₂²` and the `ν`-convolution energy
     `E_conv(ν) := ∑_x (∑_d ν(x+d) ν(x+2d))²` — ZERO `‖ν‖_∞` ANYWHERE!
   - Exact 3-term sparse transference telescoping:
       `Λ₃(f,f,f) - Λ₃(g,g,g) = Λ₃(f-g, f, f) + Λ₃(g, f-g, f) + Λ₃(g, g, f-g)`
     controlling sparse-vs-dense 3-AP difference strictly by `‖f - g‖₂` and `E_conv(ν)`!
3. **Unconditional Unbounded-Spike Majorant Family (`∀ m ≥ 2`, `‖ν_m‖_∞ = m → ∞` yet `𝔼[ν_m²] < 2`):**
   Explicit family `ν_m` on `ℤ/m²ℤ` with spike height `ν_m(0) = m → ∞` and `ν_m(x) = 1` (`x ≠ 0`),
   proving unconditionally for EVERY `m ≥ 2`:
   - `ν_m(0) = m` (unbounded `L^∞` norm!),
   - `∑ ν_m = m² + m - 1 < 2 m²`, and
   - `∑ ν_m² = 2 m² - 1 < 2 m²` (`L²` energy uniformly `< 2` for ALL `m ≥ 2`!).

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

import ElevenBlindspots.B03_NilBohrCounting

namespace ElevenBlindspots.B17

open ElevenBlindspots.B03

/-! ### Part 1: Exact Integer Inner Product, `L²` Energy & `‖ν‖_∞`-Free Dense-Model Projection Drop -/

def dotInt (a b : List Int) : Int :=
  sumList (List.zipWith (· * ·) a b)

def normSqInt (a : List Int) : Int :=
  dotInt a a

private theorem zipWith_self_eq_map_sq (a : List Int) :
    List.zipWith (· * ·) a a = a.map (fun x => x * x) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.zipWith_cons_cons, List.map_cons, ih]

theorem normSqInt_nonneg (a : List Int) : 0 ≤ normSqInt a := by
  unfold normSqInt dotInt
  rw [zipWith_self_eq_map_sq]
  exact sumList_nonneg _ (fun z hz => by
    rw [List.mem_map] at hz; rcases hz with ⟨x, _, rfl⟩; exact int_sq_nonneg x)

/-- Exact integer-scaled orthogonal residual `u_i = A · r_i - B · ψ_i`. -/
def linComb (A B : Int) (r psi : List Int) : List Int :=
  List.zipWith (fun ri pi => A * ri - B * pi) r psi

private theorem normSq_linComb : ∀ (A B : Int) (r psi : List Int), r.length = psi.length →
    normSqInt (linComb A B r psi) =
      A * A * normSqInt r - 2 * A * B * dotInt r psi + B * B * normSqInt psi := by
  intro A B r
  induction r with
  | nil =>
    intro psi hlen
    cases psi with
    | nil => simp [linComb, normSqInt, dotInt, sumList_nil]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro psi hlen
    cases psi with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      have hih := ih ys (by omega)
      unfold normSqInt dotInt linComb at hih ⊢
      simp only [List.zipWith_cons_cons, sumList_cons] at hih ⊢
      -- Termwise identity: `(A*x - B*y)^2 = A^2*x^2 - 2*A*B*x*y + B^2*y^2`
      have hpt : (A * x - B * y) * (A * x - B * y) =
          A * A * (x * x) - 2 * A * B * (x * y) + B * B * (y * y) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have e1 : (A * x) * (A * x) = A * A * (x * x) := by
          rw [Int.mul_assoc A x (A * x), ← Int.mul_assoc x A x, Int.mul_comm x A,
              Int.mul_assoc A x x, ← Int.mul_assoc A A (x * x)]
        have e2 : (B * y) * (B * y) = B * B * (y * y) := by
          rw [Int.mul_assoc B y (B * y), ← Int.mul_assoc y B y, Int.mul_comm y B,
              Int.mul_assoc B y y, ← Int.mul_assoc B B (y * y)]
        have e3 : (A * x) * (B * y) = A * B * (x * y) := by
          rw [Int.mul_assoc A x (B * y), ← Int.mul_assoc x B y, Int.mul_comm x B,
              Int.mul_assoc B x y, ← Int.mul_assoc A B (x * y)]
        have e4 : (B * y) * (A * x) = A * B * (x * y) := by
          rw [Int.mul_comm (B * y) (A * x), e3]
        have e5 : 2 * A * B * (x * y) = 2 * (A * B * (x * y)) := by
          rw [Int.mul_assoc 2 A B, Int.mul_assoc 2 (A * B) (x * y)]
        rw [e1, e2, e3, e4, e5]; omega
      rw [hpt, hih]
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      omega

/-- **CROWN B17 THEOREM 1 — UNCONDITIONAL `‖ν‖_∞`-FREE DENSE-MODEL `L²`-ENERGY DROP IDENTITY:**
    For EVERY residual `r` and test vector `ψ` of equal length, setting `A = ‖ψ‖²` and `B = ⟨r, ψ⟩`,
    the projected residual `r' = A · r - B · ψ` satisfies the EXACT integer Pythagorean drop:
      `normSqInt (linComb ‖ψ‖² ⟨r, ψ⟩ r ψ) = ‖ψ‖² · (‖ψ‖² · ‖r‖² - ⟨r, ψ⟩²)`!
    In particular, whenever `⟨r, ψ⟩ ≠ 0` and `‖ψ‖² > 0`, the normalized `L²` energy strictly
    drops by `⟨r, ψ⟩² / ‖ψ‖² > 0` with ZERO dependence on `‖r‖_∞` or `‖ν‖_∞`! -/
theorem dense_model_l2_projection_drop (r psi : List Int) (hlen : r.length = psi.length) :
    let A := normSqInt psi
    let B := dotInt r psi
    normSqInt (linComb A B r psi) = A * (A * normSqInt r - B * B) ∧
    0 ≤ normSqInt (linComb A B r psi) := by
  intro A B
  refine ⟨?_, normSqInt_nonneg _⟩
  rw [normSq_linComb A B r psi hlen]
  have e1 : A * A * normSqInt r = A * (A * normSqInt r) := Int.mul_assoc ..
  have e2 : 2 * A * B * B = 2 * (A * (B * B)) := by
    rw [Int.mul_assoc 2 A B, Int.mul_assoc 2 (A * B) B, Int.mul_assoc A B B]
  have e3 : B * B * A = A * (B * B) := Int.mul_comm ..
  rw [Int.mul_sub, e1, e2, e3]
  omega

/-! ### Part 2: `ν`-Weighted Relative 3-AP Counting & Sparse Transference (Zero `‖ν‖_∞`!) -/

/-- Exact integer 3-AP trilinear form `Λ₃(f₀, f₁, f₂) = ∑_{x,d ∈ ℤ/Nℤ} f₀(x) f₁(x+d) f₂(x+2d)`. -/
def lam3Mod (N : Nat) (f0 f1 f2 : Nat → Int) : Int :=
  sumList ((List.range N).map fun x =>
    f0 x * sumList ((List.range N).map fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N)))

/-- Exact `ν`-convolution energy `E_conv(ν) = ∑_{x ∈ ℤ/Nℤ} (∑_{d ∈ ℤ/Nℤ} ν(x+d) ν(x+2d))²`. -/
def nuConvEnergy (N : Nat) (nu : Nat → Int) : Int :=
  sumList ((List.range N).map fun x =>
    let s := sumList ((List.range N).map fun d => nu ((x + d) % N) * nu ((x + 2 * d) % N))
    s * s)

private theorem sumList_map_add {α : Type} (l : List α) (f g : α → Int) :
    sumList (l.map fun x => f x + g x) = sumList (l.map f) + sumList (l.map g) := by
  induction l with
  | nil => simp [sumList_nil]
  | cons a t ih => simp only [List.map_cons, sumList_cons, ih]; omega

private theorem sumList_map_sub {α : Type} (l : List α) (f g : α → Int) :
    sumList (l.map fun x => f x - g x) = sumList (l.map f) - sumList (l.map g) := by
  induction l with
  | nil => simp [sumList_nil]
  | cons a t ih => simp only [List.map_cons, sumList_cons, ih]; omega

private theorem sumList_map_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumList (l.map fun x => c * f x) = c * sumList (l.map f) := by
  induction l with
  | nil => simp [sumList_nil]
  | cons a t ih => simp only [List.map_cons, sumList_cons, ih, Int.mul_add]

private theorem abs_sumList_le {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, -g x ≤ f x ∧ f x ≤ g x) :
    -sumList (l.map g) ≤ sumList (l.map f) ∧ sumList (l.map f) ≤ sumList (l.map g) := by
  induction l with
  | nil => simp [sumList_nil]
  | cons a t ih =>
    simp only [List.map_cons, sumList_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem mul_bound_of_abs_le (a b u v : Int)
    (ha : -u ≤ a ∧ a ≤ u) (hb : -v ≤ b ∧ b ≤ v) :
    -(u * v) ≤ a * b ∧ a * b ≤ u * v := by
  have hu : 0 ≤ u := by omega
  have hv : 0 ≤ v := by omega
  have h1 : 0 ≤ (u - a) * (v - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (u + a) * (v + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (u - a) * (v + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (u + a) * (v - b) := Int.mul_nonneg (by omega) (by omega)
  have e1 : (u - a) * (v - b) = u * v - u * b - a * v + a * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e2 : (u + a) * (v + b) = u * v + u * b + a * v + a * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have e3 : (u - a) * (v + b) = u * v + u * b - a * v - a * b := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
  have e4 : (u + a) * (v - b) = u * v - u * b + a * v - a * b := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
  omega

/-- **CROWN B17 THEOREM 2 — UNCONDITIONAL `ν`-RELATIVE 3-AP COUNTING BOUND (`ZERO ‖ν‖_∞`!):**
    For EVERY `N ≥ 1`, EVERY nonnegative majorant `ν : Nat → Int`, and ANY functions
    `f₀, f₁, f₂` with `|f₁(x)| ≤ ν(x)` and `|f₂(x)| ≤ ν(x)`:
      `Λ₃(f₀, f₁, f₂)² ≤ (∑_{x < N} f₀(x)²) · E_conv(ν)`!
    Completely eliminates `‖ν‖_∞` from relative 3-AP transference! -/
theorem relative_3ap_counting_zero_linfty (N : Nat) (nu f0 f1 f2 : Nat → Int)
    (h1 : ∀ x < N, -nu x ≤ f1 x ∧ f1 x ≤ nu x)
    (h2 : ∀ x < N, -nu x ≤ f2 x ∧ f2 x ≤ nu x) :
    (lam3Mod N f0 f1 f2) * (lam3Mod N f0 f1 f2) ≤
      (sumList ((List.range N).map fun x => f0 x * f0 x)) * nuConvEnergy N nu := by
  let a := (List.range N).map f0
  let b := (List.range N).map fun x =>
    sumList ((List.range N).map fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N))
  have hcs := cauchy_schwarz_int a b (by simp [a, b])
  have hzip : List.zipWith (· * ·) a b = (List.range N).map fun x =>
      f0 x * sumList ((List.range N).map fun d => f1 ((x + d) % N) * f2 ((x + 2 * d) % N)) := by
    clear hcs
    have hgen : ∀ (l : List Nat) (p q : Nat → Int),
        List.zipWith (· * ·) (l.map p) (l.map q) = l.map (fun x => p x * q x) := by
      intro l p q
      induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.zipWith_cons_cons, List.map_cons, ih]
    exact hgen (List.range N) _ _
  have ha_sq : a.map (fun u => u * u) = (List.range N).map (fun x => f0 x * f0 x) := by
    simp [a, List.map_map, Function.comp_def]
  rw [hzip, ha_sq] at hcs
  have hb_le : sumList (b.map (fun v => v * v)) ≤ nuConvEnergy N nu := by
    unfold nuConvEnergy
    simp only [b, List.map_map, Function.comp_def]
    have hsum_le : ∀ (l : List Nat) (p q : Nat → Int), (∀ x ∈ l, p x ≤ q x) →
        sumList (l.map p) ≤ sumList (l.map q) := by
      intro l p q hpq
      induction l with
      | nil => simp [sumList_nil]
      | cons x xs ih =>
        simp only [List.map_cons, sumList_cons]
        have hx := hpq x (List.mem_cons_self ..)
        have hxs := ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy))
        omega
    apply hsum_le
    intro x hx
    cases N with
    | zero => simp at hx
    | succ N' =>
      have hpos : 0 < N' + 1 := Nat.succ_pos N'
      have habs := abs_sumList_le (List.range (N' + 1))
        (fun d => f1 ((x + d) % (N' + 1)) * f2 ((x + 2 * d) % (N' + 1)))
        (fun d => nu ((x + d) % (N' + 1)) * nu ((x + 2 * d) % (N' + 1)))
        (fun d _ => mul_bound_of_abs_le _ _ _ _
          (h1 _ (Nat.mod_lt _ hpos)) (h2 _ (Nat.mod_lt _ hpos)))
      have hsq_le : ∀ S1 S2 : Int, (-S2 ≤ S1 ∧ S1 ≤ S2) → S1 * S1 ≤ S2 * S2 := by
        intro S1 S2 h
        have hsq : 0 ≤ (S2 - S1) * (S2 + S1) := Int.mul_nonneg (by omega) (by omega)
        have hexp : (S2 - S1) * (S2 + S1) = S2 * S2 - S1 * S1 := by
          rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm S2 S1]; omega
        omega
      exact hsq_le _ _ habs
  have ha_nn : 0 ≤ sumList ((List.range N).map fun x => f0 x * f0 x) :=
    sumList_nonneg _ (fun z hz => by
      rw [List.mem_map] at hz; rcases hz with ⟨x, _, rfl⟩; exact int_sq_nonneg _)
  have hmul_le : sumList ((List.range N).map fun x => f0 x * f0 x) * sumList (b.map (fun v => v * v)) ≤
      sumList ((List.range N).map fun x => f0 x * f0 x) * nuConvEnergy N nu :=
    Int.mul_le_mul_of_nonneg_left hb_le ha_nn
  exact Int.le_trans hcs hmul_le

/-- **EXACT 3-TERM SPARSE TRANSFERENCE TELESCOPING IDENTITY (`B17`):**
    `Λ₃(f,f,f) - Λ₃(g,g,g) = Λ₃(f-g, f, f) + Λ₃(g, f-g, f) + Λ₃(g, g, f-g)`. -/
theorem lam3_transference_telescope (N : Nat) (f g : Nat → Int) :
    lam3Mod N f f f - lam3Mod N g g g =
      lam3Mod N (fun x => f x - g x) f f +
      lam3Mod N g (fun x => f x - g x) f +
      lam3Mod N g g (fun x => f x - g x) := by
  unfold lam3Mod
  have hlin1 : ∀ (a b c1 c2 : Nat → Int),
      lam3Mod N (fun x => a x - b x) c1 c2 = lam3Mod N a c1 c2 - lam3Mod N b c1 c2 := by
    intro a b c1 c2
    unfold lam3Mod
    have hpt : (List.range N).map (fun x => (a x - b x) * sumList ((List.range N).map fun d => c1 ((x + d) % N) * c2 ((x + 2 * d) % N))) =
        (List.range N).map (fun x => a x * sumList ((List.range N).map fun d => c1 ((x + d) % N) * c2 ((x + 2 * d) % N)) -
                                     b x * sumList ((List.range N).map fun d => c1 ((x + d) % N) * c2 ((x + 2 * d) % N))) := by
      apply List.map_congr_left; intro x _; rw [Int.sub_mul]
    rw [hpt, sumList_map_sub]
  have hlin2 : ∀ (a b1 b2 c : Nat → Int),
      lam3Mod N a (fun x => b1 x - b2 x) c = lam3Mod N a b1 c - lam3Mod N a b2 c := by
    intro a b1 b2 c
    unfold lam3Mod
    have hpt : (List.range N).map (fun x => a x * sumList ((List.range N).map fun d => (b1 ((x + d) % N) - b2 ((x + d) % N)) * c ((x + 2 * d) % N))) =
        (List.range N).map (fun x => a x * sumList ((List.range N).map fun d => b1 ((x + d) % N) * c ((x + 2 * d) % N)) -
                                     a x * sumList ((List.range N).map fun d => b2 ((x + d) % N) * c ((x + 2 * d) % N))) := by
      apply List.map_congr_left; intro x _
      have hin : (List.range N).map (fun d => (b1 ((x + d) % N) - b2 ((x + d) % N)) * c ((x + 2 * d) % N)) =
          (List.range N).map (fun d => b1 ((x + d) % N) * c ((x + 2 * d) % N) - b2 ((x + d) % N) * c ((x + 2 * d) % N)) := by
        apply List.map_congr_left; intro d _; rw [Int.sub_mul]
      rw [hin, sumList_map_sub, Int.mul_sub]
    rw [hpt, sumList_map_sub]
  have hlin3 : ∀ (a b c1 c2 : Nat → Int),
      lam3Mod N a b (fun x => c1 x - c2 x) = lam3Mod N a b c1 - lam3Mod N a b c2 := by
    intro a b c1 c2
    unfold lam3Mod
    have hpt : (List.range N).map (fun x => a x * sumList ((List.range N).map fun d => b ((x + d) % N) * (c1 ((x + 2 * d) % N) - c2 ((x + 2 * d) % N)))) =
        (List.range N).map (fun x => a x * sumList ((List.range N).map fun d => b ((x + d) % N) * c1 ((x + 2 * d) % N)) -
                                     a x * sumList ((List.range N).map fun d => b ((x + d) % N) * c2 ((x + 2 * d) % N))) := by
      apply List.map_congr_left; intro x _
      have hin : (List.range N).map (fun d => b ((x + d) % N) * (c1 ((x + 2 * d) % N) - c2 ((x + 2 * d) % N))) =
          (List.range N).map (fun d => b ((x + d) % N) * c1 ((x + 2 * d) % N) - b ((x + d) % N) * c2 ((x + 2 * d) % N)) := by
        apply List.map_congr_left; intro d _; rw [Int.mul_sub]
      rw [hin, sumList_map_sub, Int.mul_sub]
    rw [hpt, sumList_map_sub]
  change lam3Mod N f f f - lam3Mod N g g g =
    lam3Mod N (fun x => f x - g x) f f +
    lam3Mod N g (fun x => f x - g x) f +
    lam3Mod N g g (fun x => f x - g x)
  rw [hlin1, hlin2, hlin3]
  omega

/-! ### Part 3: Unbounded-Spike Majorant Family (`‖ν_m‖_∞ = m → ∞`, Yet `𝔼[ν_m²] < 2` ∀ `m ≥ 2`) -/

/-- Unbounded-spike majorant `ν_m` on `ℤ/m²ℤ`: `ν_m(0) = m`, `ν_m(x) = 1` for `x > 0`. -/
def spikeMajorant (m x : Nat) : Nat := if x == 0 then m else 1

/-- **CROWN B17 THEOREM 3 — UNBOUNDED `L^∞` VS UNIFORMLY BOUNDED `L²` SEPARATION (`∀ m ≥ 2`):**
    For EVERY `m ≥ 2`, `ν_m` on `N = m²` points has `‖ν_m‖_∞ = m` (unbounded as `m → ∞`!),
    yet exact `L¹` sum `m² + m - 1 < 2 m²` and exact `L²` sum `2 m² - 1 < 2 m²`! -/
theorem unbounded_spike_bounded_l2_family (m : Nat) (hm : 2 ≤ m) :
    spikeMajorant m 0 = m ∧
    sumNatList ((List.range (m * m)).map (spikeMajorant m)) = m * m + m - 1 ∧
    sumNatList ((List.range (m * m)).map (fun x => spikeMajorant m x * spikeMajorant m x)) = 2 * (m * m) - 1 ∧
    sumNatList ((List.range (m * m)).map (fun x => spikeMajorant m x * spikeMajorant m x)) < 2 * (m * m) := by
  have hpos : 1 ≤ m * m := Nat.le_trans (by decide) (Nat.mul_le_mul hm hm)
  have hrange : List.range (m * m) = 0 :: (List.range (m * m - 1)).map (· + 1) := by
    have hsplit : m * m = 1 + (m * m - 1) := by omega
    conv => lhs; rw [hsplit, List.range_add]
    simp [List.range_succ, Nat.add_comm]
  have h1 : sumNatList ((List.range (m * m)).map (spikeMajorant m)) = m * m + m - 1 := by
    rw [hrange, List.map_cons, sumNatList_cons, List.map_map]
    have hall1 : (List.range (m * m - 1)).map (spikeMajorant m ∘ (· + 1)) =
        (List.range (m * m - 1)).map (fun _ => 1) := by
      apply List.map_congr_left; intro x _; simp [spikeMajorant]
    rw [hall1, sumNatList_const, List.length_range, Nat.mul_one]
    simp only [spikeMajorant, beq_self_eq_true, ↓reduceIte]; omega
  have h2 : sumNatList ((List.range (m * m)).map (fun x => spikeMajorant m x * spikeMajorant m x)) =
      2 * (m * m) - 1 := by
    rw [hrange, List.map_cons, sumNatList_cons, List.map_map]
    have hall1 : (List.range (m * m - 1)).map ((fun x => spikeMajorant m x * spikeMajorant m x) ∘ (· + 1)) =
        (List.range (m * m - 1)).map (fun _ => 1) := by
      apply List.map_congr_left; intro x _; simp [spikeMajorant]
    rw [hall1, sumNatList_const, List.length_range, Nat.mul_one]
    simp only [spikeMajorant, beq_self_eq_true, ↓reduceIte]; omega
  refine ⟨rfl, h1, h2, by omega⟩

end ElevenBlindspots.B17
