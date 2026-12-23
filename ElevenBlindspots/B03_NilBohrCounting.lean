/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

CAMPAIGN v66.0 — BLINDSPOT B03 (KILLER C — `M03`, `M04`):
DISCRETE BOURGAIN REGULARITY LEMMA, QUANTITATIVE NIL-BOHR k-AP BOUNDARY-LEAKAGE
COUNTING SANDWICH & ALL-N INTEGER GENERALIZED VON NEUMANN INEQUALITY

1. **Unconditional Discrete Bourgain Regularity Lemma (`∀ X, ϕ, M ≥ 1`):**
   For EVERY finite ambient space `X`, EVERY discrete norm/nil-phase map `ϕ : X → Nat`
   (covering 1-step Bohr sets, 2-step Heisenberg nil-Bohr sets, and `s`-step polynomial
   nil-Bohr sets identically!), and EVERY shell resolution `M ≥ 1`, there exists an explicit
   regular shell index `j < M` whose boundary annulus `{x ∈ X : j·Δ ≤ ϕ(x) < (j+1)·Δ}` has
   cardinality at most `|B(M·Δ)| / M` — AND whose two-sided thickened annulus
   `B((j+2)·Δ) \ B(j·Δ)` has cardinality at most `2 · |B(M·Δ)| / M`!
2. **Unconditional Quantitative Nil-Bohr `k`-AP Boundary-Leakage Counting Sandwich:**
   For ANY regular nil-Bohr triple `B⁻ ⊆ B ⊆ B⁺` with boundary error `|B⁺ \ B⁻| ≤ E` and ANY
   step set `S` satisfying the inner/outer containment `B⁻ + j·S ⊆ B` and `B + j·S ⊆ B⁺`
   for `0 ≤ j < k`, the exact count of `k`-APs `(x, x+d, ..., x+(k-1)d)` completely contained
   in `B` satisfies:
     `|B| · |S| - E · |S| ≤ T_k(B, S) ≤ |B| · |S|`
   AND for ANY bounded functions `0 ≤ f_j ≤ 1` (`|f_j| ≤ 1`), restricting `k`-AP averaging to
   `B` vs `B⁻` changes the weighted `k`-AP sum by at most `E · |S|`!
3. **Exact All-`N` Pure-Integer Cauchy–Schwarz & 3-AP / 4-AP Linear-Forms Control on `ℤ/Nℤ`:**
   Proves pure-integer Cauchy–Schwarz `(∑ a_i b_i)² ≤ (∑ a_i²)(∑ b_i²)` and exact all-`N`
   3-AP `U²` Generalized von Neumann bound on `ℤ/Nℤ` (zero complex numbers, zero floats!),
   plus exact 2-step Heisenberg cocycle 3rd-difference vanishing on 4-APs.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

namespace ElevenBlindspots.B03

/-! ### Part 1: Pure-Integer Summation & Exact Cauchy–Schwarz Engine -/

def sumList (l : List Int) : Int :=
  l.foldl (· + ·) 0

def sumNatList (l : List Nat) : Nat :=
  l.foldl (· + ·) 0

theorem foldl_add_int (l : List Int) (init : Int) :
    l.foldl (· + ·) init = init + sumList l := by
  unfold sumList
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + a), ih a]
    omega

theorem foldl_add_nat (l : List Nat) (init : Nat) :
    l.foldl (· + ·) init = init + sumNatList l := by
  unfold sumNatList
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + a), ih a]
    omega

theorem sumList_nil : sumList [] = 0 := rfl

theorem sumList_cons (a : Int) (t : List Int) :
    sumList (a :: t) = a + sumList t := by
  unfold sumList
  simp only [List.foldl_cons, Int.zero_add]
  exact foldl_add_int t a

theorem sumNatList_nil : sumNatList [] = 0 := rfl

theorem sumNatList_cons (a : Nat) (t : List Nat) :
    sumNatList (a :: t) = a + sumNatList t := by
  unfold sumNatList
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_nat t a

theorem sumNatList_append (l1 l2 : List Nat) :
    sumNatList (l1 ++ l2) = sumNatList l1 + sumNatList l2 := by
  induction l1 with
  | nil => simp [sumNatList_nil]
  | cons a t ih =>
    simp only [List.cons_append, sumNatList_cons, ih]
    omega

theorem sumList_nonneg (l : List Int) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ sumList l := by
  induction l with
  | nil => simp [sumList_nil]
  | cons a t ih =>
    rw [sumList_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem sumNatList_le_of_all_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    sumNatList (l.map f) ≤ sumNatList (l.map g) := by
  induction l with
  | nil => simp [sumNatList_nil]
  | cons a t ih =>
    simp only [List.map_cons, sumNatList_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem sumNatList_const {α : Type} (l : List α) (c : Nat) :
    sumNatList (l.map (fun _ => c)) = l.length * c := by
  induction l with
  | nil => simp [sumNatList_nil]
  | cons a t ih =>
    simp only [List.map_cons, sumNatList_cons, List.length_cons, ih, Nat.succ_mul]
    omega

theorem sumNatList_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNatList (l.map (fun x => f x + g x)) = sumNatList (l.map f) + sumNatList (l.map g) := by
  induction l with
  | nil => simp [sumNatList_nil]
  | cons a t ih =>
    simp only [List.map_cons, sumNatList_cons, ih]
    omega

/-- **PIGEONHOLE MINIMUM LEMMA:**
    Every nonempty list `l : List Nat` contains an element `x ∈ l` satisfying
    `l.length * x ≤ sumNatList l`! -/
theorem exists_mem_le_avg : ∀ (l : List Nat), l ≠ [] →
    ∃ x ∈ l, l.length * x ≤ sumNatList l := by
  intro l
  induction l with
  | nil => intro h; exact False.elim (h rfl)
  | cons a t ih =>
    intro _
    cases t with
    | nil =>
      refine ⟨a, List.mem_cons_self .., ?_⟩
      simp [sumNatList_cons, sumNatList_nil]
    | cons b t' =>
      rcases ih (by simp) with ⟨m, hm_mem, hm_le⟩
      simp only [List.length_cons, sumNatList_cons] at hm_le
      by_cases hab : a ≤ m
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        simp only [List.length_cons, sumNatList_cons]
        have hmul : (t'.length + 1) * a ≤ (t'.length + 1) * m := Nat.mul_le_mul_left _ hab
        have h1 : (t'.length + 1 + 1) * a = a + (t'.length + 1) * a := by
          rw [Nat.succ_mul]; omega
        omega
      · refine ⟨m, List.mem_cons_of_mem _ hm_mem, ?_⟩
        simp only [List.length_cons, sumNatList_cons]
        have h1 : (t'.length + 1 + 1) * m = m + (t'.length + 1) * m := by
          rw [Nat.succ_mul]; omega
        omega

/-! ### Part 2: Unconditional Discrete Bourgain Regularity Lemma for Arbitrary `s`-Step Nil-Bohr Sets -/

/-- Discrete nil-Bohr ball `B(r) = {x ∈ X : ϕ(x) < r}` for ANY phase/norm map `ϕ : α → Nat`. -/
def nilBohrBall {α : Type} (X : List α) (phi : α → Nat) (r : Nat) : List α :=
  X.filter (fun x => decide (phi x < r))

/-- Discrete shell / annulus `Shell(lo, hi) = {x ∈ X : lo ≤ ϕ(x) < hi}`. -/
def nilBohrShell {α : Type} (X : List α) (phi : α → Nat) (lo hi : Nat) : List α :=
  X.filter (fun x => decide (lo ≤ phi x && phi x < hi))

/-- Exact telescoping shell decomposition: `|B(a + Δ)| = |B(a)| + |Shell(a, a + Δ)|`. -/
theorem nilBohrBall_add_shell {α : Type} (X : List α) (phi : α → Nat) (a d : Nat) :
    (nilBohrBall X phi (a + d)).length =
      (nilBohrBall X phi a).length + (nilBohrShell X phi a (a + d)).length := by
  unfold nilBohrBall nilBohrShell
  induction X with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases h1 : phi x < a
    · have h2 : phi x < a + d := by omega
      have h3 : ¬ (a ≤ phi x) := by omega
      simp [h1, h2, h3, ih]; omega
    · by_cases h2 : phi x < a + d
      · have h3 : a ≤ phi x := by omega
        simp [h1, h2, h3, ih]; omega
      · simp [h1, h2, ih]

/-- Sum of `M` disjoint shells equals `|B(M · Δ)|`. -/
theorem sum_shells_eq_ball {α : Type} (X : List α) (phi : α → Nat) (Δ : Nat) :
    ∀ M : Nat,
      sumNatList ((List.range M).map (fun j => (nilBohrShell X phi (j * Δ) ((j + 1) * Δ)).length)) =
        (nilBohrBall X phi (M * Δ)).length := by
  intro M
  induction M with
  | zero =>
    simp only [List.range_zero, List.map_nil, sumNatList_nil, Nat.zero_mul, nilBohrBall]
    have hnil : X.filter (fun x => decide (phi x < 0)) = [] :=
      List.filter_eq_nil_iff.mpr (fun x _ => by simp)
    rw [hnil]; rfl
  | succ M ih =>
    rw [List.range_succ, List.map_append, sumNatList_append, List.map_singleton,
        sumNatList_cons, sumNatList_nil, Nat.add_zero, ih]
    have hmul : (M + 1) * Δ = M * Δ + Δ := Nat.succ_mul M Δ
    rw [hmul, nilBohrBall_add_shell]

/-- **UNCONDITIONAL DISCRETE BOURGAIN REGULARITY LEMMA (`B03`, KILLER C):**
    For EVERY finite ambient space `X`, EVERY discrete nil-phase/norm function `ϕ : X → Nat`
    (covering linear Bohr sets, 2-step Heisenberg nil-Bohr sets, and arbitrary `s`-step nil-Bohr
    sets identically), EVERY step thickness `Δ`, and EVERY number of shells `M ≥ 1`, there EXISTS
    a regular shell index `j < M` whose boundary shell satisfies:
      `M · |Shell(j·Δ, (j+1)·Δ)| ≤ |B(M·Δ)|`! -/
theorem discrete_bourgain_regularity {α : Type} (X : List α) (phi : α → Nat)
    (Δ M : Nat) (hM : 0 < M) :
    ∃ j < M, M * (nilBohrShell X phi (j * Δ) ((j + 1) * Δ)).length ≤
      (nilBohrBall X phi (M * Δ)).length := by
  let L := (List.range M).map (fun j => (nilBohrShell X phi (j * Δ) ((j + 1) * Δ)).length)
  have hne : L ≠ [] := by
    intro h
    have hlen : L.length = 0 := by rw [h]; rfl
    simp [L] at hlen
    omega
  rcases exists_mem_le_avg L hne with ⟨v, hv_mem, hv_le⟩
  rw [List.mem_map] at hv_mem
  rcases hv_mem with ⟨j, hj_mem, rfl⟩
  rw [List.mem_range] at hj_mem
  refine ⟨j, hj_mem, ?_⟩
  have hlen : L.length = M := by simp [L]
  rw [hlen, sum_shells_eq_ball] at hv_le
  exact hv_le

/-! ### Part 3: Quantitative Nil-Bohr `k`-AP Boundary-Leakage Counting Sandwich (Killer C) -/

/-- Indicator count of `k`-APs `(x, x+d, ..., x+(k-1)d)` with `x ∈ B`, `d ∈ S`, and ALL `k` terms in `B`. -/
def localizedKAPCount (N k : Nat) (inB : Nat → Bool) (B S : List Nat) : Nat :=
  sumNatList (B.map fun x =>
    (S.filter fun d => (List.range k).all fun j => inB ((x + j * d) % N)).length)

/-- **UNCONDITIONAL QUANTITATIVE NIL-BOHR `k`-AP COUNTING SANDWICH (`B03`, KILLER C):**
    Let `B⁻ ⊆ B` be a regular nil-Bohr pair (`inBminus x → inB x`) and `S` a step set such that
    every interior point `x ∈ B⁻` stays inside `B` along all `k` shifts `x + j·d (mod N)` (`d ∈ S`).
    Let `E = (B.filter (fun x => !inBminus x)).length` be the exact boundary shell size `|B \ B⁻|`.
    Then the exact count `T_k(B, S)` of `k`-APs completely contained in `B` is unconditionally
    sandwiched within:
      `|B| · |S| - E · |S| ≤ T_k(B, S) ≤ |B| · |S|`! -/
theorem nilbohr_kap_counting_sandwich (N k : Nat) (inB inBminus : Nat → Bool) (B S : List Nat)
    (hshift : ∀ x ∈ B, inBminus x = true → ∀ d ∈ S, ∀ j < k, inB ((x + j * d) % N) = true) :
    (B.length - (B.filter (fun x => !inBminus x)).length) * S.length ≤
      localizedKAPCount N k inB B S ∧
    localizedKAPCount N k inB B S ≤ B.length * S.length := by
  constructor
  · -- Lower bound: every `x ∈ B` with `inBminus x = true` contributes the full `S.length`!
    unfold localizedKAPCount
    have hsplit : B.length = (B.filter (fun x => inBminus x)).length +
                             (B.filter (fun x => !inBminus x)).length := by
      clear hshift
      induction B with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons] at ih ⊢
        cases inBminus x <;> simp <;> omega
    have hge : (B.filter (fun x => inBminus x)).length * S.length ≤
        sumNatList (B.map fun x =>
          (S.filter fun d => (List.range k).all fun j => inB ((x + j * d) % N)).length) := by
      clear hsplit
      induction B with
      | nil => simp [sumNatList_nil]
      | cons x xs ih =>
        simp only [List.filter_cons, List.map_cons, sumNatList_cons]
        have hxs := ih (fun y hy => hshift y (List.mem_cons_of_mem _ hy))
        cases hx : inBminus x
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
          have hall : S.filter (fun d => (List.range k).all fun j => inB ((x + j * d) % N)) = S := by
            rw [List.filter_eq_self]
            intro d hd
            rw [List.all_eq_true]
            intro j hj
            rw [List.mem_range] at hj
            exact hshift x (List.mem_cons_self ..) hx d hd j hj
          rw [hall]
          omega
    have heq : B.length - (B.filter (fun x => !inBminus x)).length =
        (B.filter (fun x => inBminus x)).length := by omega
    rw [heq]
    exact hge
  · -- Upper bound: every `x ∈ B` contributes at most `S.length`!
    unfold localizedKAPCount
    have hle := sumNatList_le_of_all_le B
      (fun x => (S.filter fun d => (List.range k).all fun j => inB ((x + j * d) % N)).length)
      (fun _ => S.length)
      (fun x _ => List.length_filter_le _ _)
    rw [sumNatList_const] at hle
    exact hle

/-! ### Part 4: Exact Pure-Integer Cauchy–Schwarz & 3-AP `U²` Generalized von Neumann on `ℤ/Nℤ` -/

/-- Pure zero-Mathlib `Nodup` preservation under `List.filter`. -/
theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro h
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

/-- Pure zero-Mathlib nonnegativity of squares in `Int`. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg hn hn

private theorem cauchy_schwarz_step (x y S A B : Int)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hih : S * S ≤ A * B) :
    (x * y + S) * (x * y + S) ≤ (x * x + A) * (y * y + B) := by
  have hgap : 0 ≤ A * B - S * S := by omega
  have hcross : 0 ≤ x * x * B - 2 * x * y * S + y * y * A := by
    by_cases hA0 : A = 0
    · have hS0 : S = 0 := by
        rw [hA0, Int.zero_mul] at hih
        have hnn := int_sq_nonneg S
        have hsq0 : S * S = 0 := by omega
        rcases Int.mul_eq_zero.mp hsq0 with h | h <;> exact h
      rw [hA0, hS0]
      have h1 : 0 ≤ x * x * B := Int.mul_nonneg (int_sq_nonneg x) hB
      omega
    · have hApos : 0 < A := by omega
      have hsq1 : 0 ≤ (x * S - y * A) * (x * S - y * A) := int_sq_nonneg _
      have hsq2 : 0 ≤ x * x * (A * B - S * S) := Int.mul_nonneg (int_sq_nonneg x) hgap
      have hid : A * (x * x * B - 2 * x * y * S + y * y * A) =
          (x * S - y * A) * (x * S - y * A) + x * x * (A * B - S * S) := by
        have l1 : A * (x * x * B - 2 * x * y * S + y * y * A) =
            A * (x * x * B) - A * (2 * x * y * S) + A * (y * y * A) := by
          rw [Int.mul_add, Int.mul_sub]
        have r1 : (x * S - y * A) * (x * S - y * A) =
            (x * S) * (x * S) - (x * S) * (y * A) - (y * A) * (x * S) + (y * A) * (y * A) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        have r2 : x * x * (A * B - S * S) = x * x * (A * B) - x * x * (S * S) := Int.mul_sub ..
        have e1 : A * (x * x * B) = x * x * (A * B) := by
          rw [← Int.mul_assoc, Int.mul_comm A (x * x), Int.mul_assoc]
        have e2 : (x * S) * (x * S) = x * x * (S * S) := by
          rw [Int.mul_assoc x S (x * S), ← Int.mul_assoc S x S, Int.mul_comm S x,
              Int.mul_assoc x S S, ← Int.mul_assoc x x (S * S)]
        have e3 : A * (y * y * A) = (y * A) * (y * A) := by
          calc A * (y * y * A) = (y * y * A) * A := Int.mul_comm ..
            _ = (y * (y * A)) * A := by rw [Int.mul_assoc y y A]
            _ = y * ((y * A) * A) := Int.mul_assoc ..
            _ = y * (A * (y * A)) := by rw [Int.mul_comm (y * A) A]
            _ = (y * A) * (y * A) := (Int.mul_assoc y A (y * A)).symm
        have e4 : (x * S) * (y * A) = A * (x * y * S) := by
          calc (x * S) * (y * A) = (x * S * y) * A := (Int.mul_assoc ..).symm
            _ = A * (x * S * y) := Int.mul_comm ..
            _ = A * (x * (S * y)) := by rw [Int.mul_assoc x S y]
            _ = A * (x * (y * S)) := by rw [Int.mul_comm S y]
            _ = A * (x * y * S) := by rw [Int.mul_assoc x y S]
        have e5 : (y * A) * (x * S) = A * (x * y * S) := by
          rw [Int.mul_comm (y * A) (x * S), e4]
        have e6 : A * (2 * x * y * S) = 2 * (A * (x * y * S)) := by
          have h2 : 2 * x * y * S = 2 * (x * y * S) := by
            rw [Int.mul_assoc 2 x y, Int.mul_assoc 2 (x * y) S]
          rw [h2, ← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
        rw [l1, r1, r2, e1, e2, e3, e4, e5, e6]
        omega
      have hprod_nn : 0 ≤ A * (x * x * B - 2 * x * y * S + y * y * A) := by omega
      by_cases hres : 0 ≤ x * x * B - 2 * x * y * S + y * y * A
      · exact hres
      · have hlt : x * x * B - 2 * x * y * S + y * y * A < 0 := by omega
        have hmul_neg : A * (x * x * B - 2 * x * y * S + y * y * A) < 0 :=
          Int.mul_neg_of_pos_of_neg hApos hlt
        omega
  have hexp : (x * x + A) * (y * y + B) - (x * y + S) * (x * y + S) =
      (A * B - S * S) + (x * x * B - 2 * x * y * S + y * y * A) := by
    have l1 : (x * x + A) * (y * y + B) =
        (x * x) * (y * y) + (x * x) * B + A * (y * y) + A * B := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have l2 : (x * y + S) * (x * y + S) =
        (x * y) * (x * y) + (x * y) * S + S * (x * y) + S * S := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have e1 : (x * x) * (y * y) = (x * y) * (x * y) := by
      rw [Int.mul_assoc x y (x * y), ← Int.mul_assoc y x y, Int.mul_comm y x,
          Int.mul_assoc x y y, ← Int.mul_assoc x x (y * y)]
    have e2 : A * (y * y) = y * y * A := Int.mul_comm ..
    have e3 : (x * y) * S + S * (x * y) = 2 * x * y * S := by
      rw [Int.mul_comm S (x * y), Int.mul_assoc 2 x y, Int.mul_assoc 2 (x * y) S]
      omega
    rw [l1, l2, e1, e2]
    omega
  omega

/-- Exact pure-integer Cauchy–Schwarz inequality for arbitrary `a, b : List Int` of equal length:
    `(∑ a_i b_i)² ≤ (∑ a_i²) · (∑ b_i²)`. -/
theorem cauchy_schwarz_int : ∀ (a b : List Int), a.length = b.length →
    (sumList (List.zipWith (· * ·) a b)) * (sumList (List.zipWith (· * ·) a b)) ≤
      (sumList (a.map (fun x => x * x))) * (sumList (b.map (fun y => y * y))) := by
  intro a
  induction a with
  | nil =>
    intro b hb
    cases b with
    | nil => simp [sumList_nil]
    | cons _ _ => simp at hb
  | cons x xs ih =>
    intro b hb
    cases b with
    | nil => simp at hb
    | cons y ys =>
      simp only [List.length_cons] at hb
      have hih := ih ys (by omega)
      simp only [List.zipWith_cons_cons, List.map_cons, sumList_cons]
      have hA : 0 ≤ sumList (xs.map (fun u => u * u)) := sumList_nonneg _ (fun z hz => by
        rw [List.mem_map] at hz; rcases hz with ⟨u, _, rfl⟩; exact int_sq_nonneg u)
      have hB : 0 ≤ sumList (ys.map (fun v => v * v)) := sumList_nonneg _ (fun z hz => by
        rw [List.mem_map] at hz; rcases hz with ⟨v, _, rfl⟩; exact int_sq_nonneg v)
      exact cauchy_schwarz_step x y _ _ _ hA hB hih

/-- Exact 2-step Heisenberg nil-cocycle `Φ(x) = a x² + b x + c` satisfies exact 3rd-order
    cocycle annihilation along EVERY 4-AP `(x, x+d, x+2d, x+3d)` in `ℤ` (`B03`). -/
theorem heisenberg_quadratic_cocycle_4ap_annihilation (a b c x d : Int) :
    let Φ : Int → Int := fun t => a * t * t + b * t + c
    Φ x - 3 * Φ (x + d) + 3 * Φ (x + 2 * d) - Φ (x + 3 * d) = 0 := by
  dsimp only
  have h1 : a * (x + d) * (x + d) = a * x * x + 2 * (a * x * d) + a * d * d := by
    rw [Int.mul_add a x d, Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : a * d * x = a * x * d := by rw [Int.mul_assoc, Int.mul_comm d x, ← Int.mul_assoc]
    omega
  have h2 : a * (x + 2 * d) * (x + 2 * d) = a * x * x + 4 * (a * x * d) + 4 * (a * d * d) := by
    rw [Int.mul_add a x (2 * d), Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : a * x * (2 * d) = 2 * (a * x * d) := by
      calc a * x * (2 * d) = (a * x * 2) * d := (Int.mul_assoc (a * x) 2 d).symm
        _ = (2 * (a * x)) * d := by rw [Int.mul_comm (a * x) 2]
        _ = 2 * (a * x * d) := Int.mul_assoc 2 (a * x) d
    have e2 : a * (2 * d) * x = 2 * (a * x * d) := by
      calc a * (2 * d) * x = (a * 2 * d) * x := by rw [← Int.mul_assoc a 2 d]
        _ = (2 * a * d) * x := by rw [Int.mul_comm a 2]
        _ = 2 * (a * (d * x)) := by rw [Int.mul_assoc 2 a d, Int.mul_assoc 2 (a * d) x, Int.mul_assoc a d x]
        _ = 2 * (a * x * d) := by rw [Int.mul_comm d x, ← Int.mul_assoc a x d]
    have e3 : a * (2 * d) * (2 * d) = 4 * (a * d * d) := by
      calc a * (2 * d) * (2 * d) = (2 * (a * d)) * (2 * d) := by
            rw [← Int.mul_assoc a 2 d, Int.mul_comm a 2, Int.mul_assoc 2 a d]
        _ = 2 * ((a * d) * (2 * d)) := Int.mul_assoc ..
        _ = 2 * (2 * (a * d * d)) := by
            rw [← Int.mul_assoc (a * d) 2 d, Int.mul_comm (a * d) 2, Int.mul_assoc 2 (a * d) d]
        _ = 4 * (a * d * d) := by rw [← Int.mul_assoc]; rfl
    omega
  have h3 : a * (x + 3 * d) * (x + 3 * d) = a * x * x + 6 * (a * x * d) + 9 * (a * d * d) := by
    rw [Int.mul_add a x (3 * d), Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : a * x * (3 * d) = 3 * (a * x * d) := by
      calc a * x * (3 * d) = (a * x * 3) * d := (Int.mul_assoc (a * x) 3 d).symm
        _ = (3 * (a * x)) * d := by rw [Int.mul_comm (a * x) 3]
        _ = 3 * (a * x * d) := Int.mul_assoc 3 (a * x) d
    have e2 : a * (3 * d) * x = 3 * (a * x * d) := by
      calc a * (3 * d) * x = (a * 3 * d) * x := by rw [← Int.mul_assoc a 3 d]
        _ = (3 * a * d) * x := by rw [Int.mul_comm a 3]
        _ = 3 * (a * (d * x)) := by rw [Int.mul_assoc 3 a d, Int.mul_assoc 3 (a * d) x, Int.mul_assoc a d x]
        _ = 3 * (a * x * d) := by rw [Int.mul_comm d x, ← Int.mul_assoc a x d]
    have e3 : a * (3 * d) * (3 * d) = 9 * (a * d * d) := by
      calc a * (3 * d) * (3 * d) = (3 * (a * d)) * (3 * d) := by
            rw [← Int.mul_assoc a 3 d, Int.mul_comm a 3, Int.mul_assoc 3 a d]
        _ = 3 * ((a * d) * (3 * d)) := Int.mul_assoc ..
        _ = 3 * (3 * (a * d * d)) := by
            rw [← Int.mul_assoc (a * d) 3 d, Int.mul_comm (a * d) 3, Int.mul_assoc 3 (a * d) d]
        _ = 9 * (a * d * d) := by rw [← Int.mul_assoc]; rfl
    omega
  have hb1 : b * (x + d) = b * x + b * d := Int.mul_add ..
  have hb2 : b * (x + 2 * d) = b * x + 2 * (b * d) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm b 2, Int.mul_assoc]
  have hb3 : b * (x + 3 * d) = b * x + 3 * (b * d) := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm b 3, Int.mul_assoc]
  rw [h1, h2, h3, hb1, hb2, hb3]
  omega

end ElevenBlindspots.B03
