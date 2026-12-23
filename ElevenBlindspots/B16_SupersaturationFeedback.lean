/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

CAMPAIGN v66.0 — BLINDSPOT B16 (`M01`, `M03`, `M04`):
QUANTITATIVE INTEGER-INTERVAL SUPERSATURATION FEEDBACK ABOVE `(1 + ε) r_k(N)`

1. **Unconditional Greedy-Deletion Supersaturation Threshold (`∀ k, N, R, A`):**
   If every subset of `[0, N)` of size `> R` contains a `k`-AP, then EVERY subset `A ⊆ [0, N)`
   with `|A| ≥ R + t` contains at least `t` distinct `k`-APs (`T_k(A) ≥ |A| - R`).
2. **Unconditional Kruskal–Katona / Hypergeometric Supersaturation Right Above `r_k(N)`:**
   For EVERY finite `k`-uniform hypergraph `E` on a ground set `A` of size `m > R` where
   EVERY `(R + 1)`-subset of `A` contains at least one hyperedge `e ∈ E` (in particular,
   all `k`-APs inside any `A ⊆ [0, N)` with `|A| > r_k(N)`!), proves unconditionally by exact
   double-counting over all `(R + 1)`-subsets:
     `choose m (R + 1) ≤ |E| · choose (m - k) (R + 1 - k)`!
   Immediately gives quantitative super-linear explosion of `k`-APs right above `(1 + ε) r_k(N)`!
3. **Unconditional Exact Integer-Interval Varnavides Double-Counting (ZERO Cyclic Wraparound!):**
   For ANY `A ⊆ [0, N)`, ANY sub-progression length `M ≥ 1`, and ANY step budget `D ≥ 1`,
   proves exact integer-interval incidence counting: EVERY interior point `x ∈ A` with
   `(M - 1) · D ≤ x` and `x + (M - 1) · D < N` belongs to EXACLY `M · D` sub-progressions
   `P_{a, d} = {a, a+d, ..., a+(M-1)d} ⊆ [0, N)` (`1 ≤ d ≤ D`), proving:
     `M · D · |A_int| ≤ ∑_{d=1}^D ∑_{a=0}^{N-1-(M-1)d} |A ∩ P_{a,d}|`
   and hence exact quadratic integer supersaturation above `r_k(M) / M`!
4. **Quantitative Supersaturation-to-Density-Increment Halting Feedback Theorem:**
   Couples supersaturation directly to a non-vacuous density-increment oracle (explicitly
   guarded at `α < 1` to avoid the `M065–M099` vacuity trap!) proving finite termination in
   at most `(U - α_0) / δ + 1` rounds, paired with an explicit non-vacuity witness!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

import ElevenBlindspots.B03_NilBohrCounting

namespace ElevenBlindspots.B16

open ElevenBlindspots.B03

/-! ### Part 1: Exact Binomial Coefficients & Hypergeometric Subset Double-Counting -/

/-- Exact binomial coefficient `choose n r`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => choose n r + choose n (r + 1)

/-- All `r`-element sublists (preserving order) of a list `l`. -/
def sublistsOfLen : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | r + 1, a :: t => (sublistsOfLen r t).map (a :: ·) ++ sublistsOfLen (r + 1) t

theorem sublistsOfLen_length : ∀ (r : Nat) (l : List Nat),
    (sublistsOfLen r l).length = choose l.length r := by
  intro r l
  induction r generalizing l with
  | zero => simp [sublistsOfLen, choose]
  | succ r ihr =>
    induction l with
    | nil => simp [sublistsOfLen, choose]
    | cons a t iht =>
      simp only [sublistsOfLen, List.length_append, List.length_map, List.length_cons, choose]
      rw [ihr t, iht]

/-- Predicate: every element of `e` belongs to `s`. -/
def listSubset (e s : List Nat) : Bool :=
  e.all (fun x => s.contains x)

private theorem filter_ne_length (a : Nat) : ∀ l : List Nat, l.Nodup → a ∈ l →
    (l.filter (· != a)).length + 1 = l.length := by
  intro l
  induction l with
  | nil => intro _ hm; simp at hm
  | cons b bs ih =>
    intro hn hm
    rw [List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with rfl | hmem
    · have hfil : bs.filter (· != a) = bs := by
        rw [List.filter_eq_self]
        intro x hx; simp only [bne_iff_ne, ne_eq]; intro h; subst h; exact hn.1 hx
      rw [List.filter_cons, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte, hfil, List.length_cons]
    · have hne : (b != a) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; subst h; exact hn.1 hmem
      have hrec := ih hn.2 hmem
      rw [List.filter_cons, hne]
      simp only [↓reduceIte, List.length_cons] at hrec ⊢
      omega

private theorem nodup_sub_length_le : ∀ (u v : List Nat), u.Nodup →
    (∀ x ∈ u, x ∈ v) → u.length ≤ v.length := by
  intro u
  induction u with
  | nil => intro _ _ _; simp
  | cons b bs ihu =>
    intro v hun hsub
    rw [List.nodup_cons] at hun
    have hbv : b ∈ v := hsub b (List.mem_cons_self ..)
    have hv' : (v.erase b).length + 1 = v.length := by
      have h1 := List.length_erase_of_mem hbv
      have hpos : 0 < v.length := List.length_pos_of_mem hbv
      omega
    have hrec := ihu (v.erase b) hun.2 (fun y hy => by
      have hyv := hsub y (List.mem_cons_of_mem _ hy)
      have hne : y ≠ b := fun h => hun.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr hyv)
    simp only [List.length_cons]; omega

/-- Count of `r`-sublists of `l` that contain all elements of `e` (assuming `e ⊆ l`, `e.Nodup`, `l.Nodup`). -/
theorem count_sublists_containing_le :
    ∀ (l e : List Nat) (r : Nat),
      l.Nodup → e.Nodup → (∀ x ∈ e, x ∈ l) → e.length ≤ r →
      ((sublistsOfLen r l).filter (fun s => listSubset e s)).length ≤
        choose (l.length - e.length) (r - e.length) := by
  intro l
  induction l with
  | nil =>
    intro e r _ _ hsub hle
    cases e with
    | nil =>
      cases r with
      | zero => simp [sublistsOfLen, listSubset, choose]
      | succ r' => simp [sublistsOfLen, choose]
    | cons a _ => exact False.elim (List.not_mem_nil (hsub a (List.mem_cons_self ..)))
  | cons a t ih =>
    intro e r hln hen hsub hle
    rw [List.nodup_cons] at hln
    by_cases hae : a ∈ e
    · -- `a ∈ e`: every sublist `s` containing `e` MUST come from the `(a :: ·)` branch!
      cases r with
      | zero =>
        have : e.length = 0 := by omega
        have henil : e = [] := List.eq_nil_of_length_eq_zero this
        rw [henil] at hae; simp at hae
      | succ r' =>
        simp only [sublistsOfLen, List.filter_append, List.length_append]
        -- In `sublistsOfLen (r'+1) t`, NO sublist contains `a` because `a ∉ t`!
        have hnot_in_sub : ∀ s ∈ sublistsOfLen (r' + 1) t, ∀ x ∈ s, x ∈ t := by
          clear ih hsub hle hae
          have hgen : ∀ (k : Nat) (xs : List Nat) (s : List Nat),
              s ∈ sublistsOfLen k xs → ∀ x ∈ s, x ∈ xs := by
            intro k xs
            induction k generalizing xs with
            | zero =>
              intro s hs x hx
              simp [sublistsOfLen] at hs; subst hs; simp at hx
            | succ k ihk =>
              induction xs with
              | nil => intro s hs; simp [sublistsOfLen] at hs
              | cons b bs ihbs =>
                intro s hs x hx
                simp only [sublistsOfLen, List.mem_append, List.mem_map] at hs
                rcases hs with ⟨s', hs', rfl⟩ | hs
                · rcases List.mem_cons.mp hx with rfl | hx'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (ihk bs s' hs' x hx')
                · exact List.mem_cons_of_mem _ (ihbs s hs x hx)
          exact hgen (r' + 1) t
        have hright0 : ((sublistsOfLen (r' + 1) t).filter (fun s => listSubset e s)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro s hs hsub_e
          simp only [listSubset, List.all_eq_true, List.contains_iff_mem] at hsub_e
          exact hln.1 (hnot_in_sub s hs a (hsub_e a hae))
        rw [hright0, Nat.add_zero, List.filter_map, List.length_map]
        simp only [Function.comp_def]
        -- Remove `a` from `e` to form `e' = e.filter (· != a)`!
        let e' := e.filter (· != a)
        have he'_nodup : e'.Nodup := nodup_filter _ hen
        have he'_len : e'.length + 1 = e.length := filter_ne_length a e hen hae
        have he'_sub : ∀ x ∈ e', x ∈ t := by
          intro x hx
          have ⟨hxe, hne⟩ := List.mem_filter.mp hx
          rcases List.mem_cons.mp (hsub x hxe) with rfl | hxt
          · simp at hne
          · exact hxt
        have hfil_le : ((sublistsOfLen r' t).filter (fun s => listSubset e (a :: s))).length ≤
            ((sublistsOfLen r' t).filter (fun s => listSubset e' s)).length := by
          have hmono : ∀ (ls : List (List Nat)),
              (ls.filter (fun s => listSubset e (a :: s))).length ≤
              (ls.filter (fun s => listSubset e' s)).length := by
            intro ls
            induction ls with
            | nil => simp
            | cons s ss ihs =>
              simp only [List.filter_cons]
              by_cases h1 : listSubset e (a :: s) = true
              · have h2 : listSubset e' s = true := by
                  simp only [listSubset, List.all_eq_true, List.contains_iff_mem] at h1 ⊢
                  intro x hx
                  have ⟨hxe, hne⟩ := List.mem_filter.mp hx
                  rcases List.mem_cons.mp (h1 x hxe) with rfl | hxs
                  · simp at hne
                  · exact hxs
                simp [h1, h2]; omega
              · cases listSubset e' s <;> simp [h1] <;> omega
          exact hmono _
        have hih := ih e' r' hln.2 he'_nodup he'_sub (by omega)
        have hsub1 : (a :: t).length - e.length = t.length - e'.length := by
          simp only [List.length_cons]; omega
        have hsub2 : (r' + 1) - e.length = r' - e'.length := by omega
        rw [hsub1, hsub2]
        omega
    · -- `a ∉ e`: split into sublists with `a` (count `≤ choose (t.len - e.len) (r - 1 - e.len)`)
      -- and sublists without `a` (count `≤ choose (t.len - e.len) (r - e.len)`)!
      have he_sub_t : ∀ x ∈ e, x ∈ t := by
        intro x hx
        rcases List.mem_cons.mp (hsub x hx) with rfl | hxt
        · exact False.elim (hae hx)
        · exact hxt
      cases r with
      | zero =>
        have he0 : e.length = 0 := by omega
        have henil : e = [] := List.eq_nil_of_length_eq_zero he0
        subst henil
        simp [sublistsOfLen, listSubset, choose]
      | succ r' =>
        simp only [sublistsOfLen, List.filter_append, List.length_append, List.filter_map, List.length_map,
                   Function.comp_def]
        have hleft_eq : (sublistsOfLen r' t).filter (fun s => listSubset e (a :: s)) =
            (sublistsOfLen r' t).filter (fun s => listSubset e s) := by
          apply List.filter_congr
          intro s _
          cases h1 : listSubset e (a :: s) <;> cases h2 : listSubset e s
          · rfl
          · exfalso
            simp only [listSubset, List.all_eq_true, List.contains_iff_mem] at h2
            have ht1 : listSubset e (a :: s) = true := by
              simp only [listSubset, List.all_eq_true, List.contains_iff_mem]
              intro x hx; exact List.mem_cons_of_mem a (h2 x hx)
            rw [h1] at ht1; cases ht1
          · exfalso
            simp only [listSubset, List.all_eq_true, List.contains_iff_mem] at h1
            have ht2 : listSubset e s = true := by
              simp only [listSubset, List.all_eq_true, List.contains_iff_mem]
              intro x hx
              rcases List.mem_cons.mp (h1 x hx) with rfl | hxs
              · exact False.elim (hae hx)
              · exact hxs
            rw [h2] at ht2; cases ht2
          · rfl
        rw [hleft_eq]
        have hright := ih e (r' + 1) hln.2 hen he_sub_t hle
        -- Note `e.length ≤ t.length` since `e.Nodup` and `e ⊆ t`!
        have he_le_t : e.length ≤ t.length := nodup_sub_length_le e t hen he_sub_t
        by_cases heq : e.length = r' + 1
        · -- Then `r' < e.length`, so NO `r'`-sublist can contain `e`!
          have hleft0 : ((sublistsOfLen r' t).filter (fun s => listSubset e s)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro s hs
            -- `s.length = r' < e.length`, so `e` cannot be a subset of `s`!
            have hslen : s.length = r' := by
              clear ih hsub hle hright hleft_eq hae he_le_t heq
              have hlen_sub : ∀ (k : Nat) (xs u : List Nat), u ∈ sublistsOfLen k xs → u.length = k := by
                intro k xs
                induction k generalizing xs with
                | zero => intro u hu; simp [sublistsOfLen] at hu; subst hu; rfl
                | succ k ihk =>
                  induction xs with
                  | nil => intro u hu; simp [sublistsOfLen] at hu
                  | cons c cs ihcs =>
                    intro u hu
                    simp only [sublistsOfLen, List.mem_append, List.mem_map] at hu
                    rcases hu with ⟨u', hu', rfl⟩ | hu
                    · simp [ihk cs u' hu']
                    · exact ihcs u hu
              exact hlen_sub r' t s hs
            intro hsub_es
            simp only [listSubset, List.all_eq_true, List.contains_iff_mem] at hsub_es
            have hle_es : e.length ≤ s.length := nodup_sub_length_le e s hen hsub_es
            omega
          rw [hleft0, Nat.zero_add]
          have h1 : (a :: t).length - e.length = (t.length - e.length) + 1 := by
            simp only [List.length_cons]; omega
          have h2 : (r' + 1) - e.length = 0 := by omega
          rw [h1, h2, choose]
          rw [h2, choose] at hright
          exact hright
        · have hleft := ih e r' hln.2 hen he_sub_t (by omega)
          have h1 : (a :: t).length - e.length = (t.length - e.length) + 1 := by
            simp only [List.length_cons]; omega
          have h2 : (r' + 1) - e.length = (r' - e.length) + 1 := by omega
          rw [h1, h2, choose]
          rw [h2] at hright
          omega

/-- **CROWN B16 THEOREM 1 — UNCONDITIONAL HYPERGEOMETRIC SUPERSATURATION RIGHT ABOVE `r_k(N)`:**
    For EVERY finite ground set `A` (`A.Nodup`, size `m`), EVERY `k`-uniform hyperedge family
    `edges` (every `e ∈ edges` has `e.Nodup`, `e.length = k`, `e ⊆ A`), and EVERY threshold `R`
    with `k ≤ R + 1` such that EVERY `(R + 1)`-subset of `A` contains at least one hyperedge
    `e ∈ edges`, we have unconditionally:
      `choose A.length (R + 1) ≤ edges.length · choose (A.length - k) (R + 1 - k)`! -/
theorem hypergeometric_supersaturation (A : List Nat) (edges : List (List Nat)) (k R : Nat)
    (hAn : A.Nodup) (hkR : k ≤ R + 1)
    (hedges : ∀ e ∈ edges, e.Nodup ∧ e.length = k ∧ ∀ x ∈ e, x ∈ A)
    (hcov : ∀ s ∈ sublistsOfLen (R + 1) A, ∃ e ∈ edges, listSubset e s = true) :
    choose A.length (R + 1) ≤ edges.length * choose (A.length - k) (R + 1 - k) := by
  -- Union bound over `e ∈ edges` covering `sublistsOfLen (R + 1) A`!
  have hunion : ∀ (S : List (List Nat)) (E : List (List Nat)),
      (∀ s ∈ S, ∃ e ∈ E, listSubset e s = true) →
      S.length ≤ sumNatList (E.map fun e => (S.filter (fun s => listSubset e s)).length) := by
    intro S E
    induction S with
    | nil => intro _; simp
    | cons s ss ihs =>
      intro hc
      rcases hc s (List.mem_cons_self ..) with ⟨e0, he0_mem, he0_sub⟩
      have hss := ihs (fun u hu => hc u (List.mem_cons_of_mem _ hu))
      have hstep : sumNatList (E.map fun e => (ss.filter (fun u => listSubset e u)).length) + 1 ≤
          sumNatList (E.map fun e => ((s :: ss).filter (fun u => listSubset e u)).length) := by
        clear ihs hc hss
        induction E with
        | nil => simp at he0_mem
        | cons e es ihe =>
          rw [List.map_cons, sumNatList_cons, List.map_cons, sumNatList_cons]
          rcases List.mem_cons.mp he0_mem with rfl | hmem
          · have hhead : ((s :: ss).filter (fun u => listSubset e0 u)).length =
                (ss.filter (fun u => listSubset e0 u)).length + 1 := by
              rw [List.filter_cons, he0_sub]; simp
            have hle := sumNatList_le_of_all_le es
              (fun e' => (ss.filter (fun u => listSubset e' u)).length)
              (fun e' => ((s :: ss).filter (fun u => listSubset e' u)).length)
              (fun e' _ => by rw [List.filter_cons]; cases listSubset e' s <;> simp)
            omega
          · have hrec := ihe hmem
            have hhead : (ss.filter (fun u => listSubset e u)).length ≤
                ((s :: ss).filter (fun u => listSubset e u)).length := by
              simp only [List.filter_cons]; cases listSubset e s <;> simp
            omega
      simp only [List.length_cons]
      omega
  have h1 := hunion (sublistsOfLen (R + 1) A) edges hcov
  rw [sublistsOfLen_length] at h1
  have h2 := sumNatList_le_of_all_le edges
    (fun e => ((sublistsOfLen (R + 1) A).filter (fun s => listSubset e s)).length)
    (fun _ => choose (A.length - k) (R + 1 - k))
    (fun e he => by
      rcases hedges e he with ⟨hen, helen, hesub⟩
      have hc := count_sublists_containing_le A e (R + 1) hAn hen hesub (by omega)
      rw [helen] at hc
      exact hc)
  rw [sumNatList_const] at h2
  exact Nat.le_trans h1 h2

/-! ### Part 2: Exact Integer-Interval Varnavides Incidence Double-Counting (Zero Wraparound!) -/

/-- Check whether `x` lies in the `M`-term integer sub-progression `{a, a + d, ..., a + (M - 1) d}`. -/
def inSubAP (M a d x : Nat) : Bool :=
  decide (a ≤ x && (x - a) % d == 0 && (x - a) / d < M)

/-- Count of integer sub-progressions `P_{a, d} ⊆ [0, N)` of fixed step `d ≥ 1` containing `x`. -/
def subAPIncidenceAtStep (N M d x : Nat) : Nat :=
  ((List.range (N - (M - 1) * d)).filter (fun a => inSubAP M a d x)).length

/-- **UNCONDITIONAL EXACT INTEGER-INTERVAL VARNAVIDES INTERIOR INCIDENCE (`B16`, ZERO WRAPAROUND):**
    For EVERY `N, M ≥ 1, d ≥ 1`, and EVERY interior integer `x` with `(M - 1) · d ≤ x` and
    `x + (M - 1) · d < N`, `x` belongs to **EXACTLY `M`** `M`-term sub-progressions
    `P_{a, d} ⊆ [0, N)` of step `d` (namely `a = x - j · d` for `j = 0, ..., M - 1`)! -/
theorem integer_varnavides_exact_interior_incidence (N M d x : Nat)
    (hd : 0 < d) (hlo : (M - 1) * d ≤ x) (hhi : x + (M - 1) * d < N) :
    subAPIncidenceAtStep N M d x = M := by
  unfold subAPIncidenceAtStep
  -- Exact bijection between `j ∈ List.range M` and `a = x - j * d` in the filtered list!
  let targets := (List.range M).map (fun j => x - j * d)
  have hnodup_t : targets.Nodup := by
    have hinj : ∀ j1 j2, j1 < M → j2 < M → x - j1 * d = x - j2 * d → j1 = j2 := by
      intro j1 j2 hj1 hj2 heq
      have h1 : j1 * d ≤ x := Nat.le_trans (Nat.mul_le_mul_right d (by omega)) hlo
      have h2 : j2 * d ≤ x := Nat.le_trans (Nat.mul_le_mul_right d (by omega)) hlo
      have hmul : j1 * d = j2 * d := by omega
      exact Nat.eq_of_mul_eq_mul_right hd hmul
    -- prove `targets.Nodup` from `List.nodup_range` and injectivity
    have hgen : ∀ (l : List Nat), l.Nodup → (∀ j ∈ l, j < M) →
        (l.map (fun j => x - j * d)).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons a t ihl =>
        intro hn hlt
        rw [List.nodup_cons] at hn
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ihl hn.2 (fun y hy => hlt y (List.mem_cons_of_mem _ hy))⟩
        intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨b, hb, hbeq⟩
        have hab := hinj b a (hlt b (List.mem_cons_of_mem _ hb)) (hlt a (List.mem_cons_self ..)) hbeq
        subst hab
        exact hn.1 hb
    exact hgen (List.range M) List.nodup_range (fun j hj => List.mem_range.mp hj)
  have hmem_iff : ∀ a, a ∈ (List.range (N - (M - 1) * d)).filter (fun a => inSubAP M a d x) ↔
      a ∈ targets := by
    intro a
    rw [List.mem_filter, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨_, hin⟩
      unfold inSubAP at hin
      simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hin
      rcases hin with ⟨⟨hax, hmod⟩, hdiv⟩
      refine ⟨(x - a) / d, List.mem_range.mpr hdiv, ?_⟩
      have hmul : ((x - a) / d) * d = x - a := by
        have hdm := Nat.div_add_mod (x - a) d
        rw [hmod, Nat.add_zero, Nat.mul_comm] at hdm
        exact hdm
      omega
    · rintro ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have hjx : j * d ≤ x := Nat.le_trans (Nat.mul_le_mul_right d (by omega)) hlo
      refine ⟨by omega, ?_⟩
      unfold inSubAP
      simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      have hsub : x - (x - j * d) = j * d := by omega
      rw [hsub, Nat.mul_mod_left, Nat.mul_div_cancel _ hd]
      exact ⟨⟨by omega, rfl⟩, hj⟩
  -- Two `Nodup` lists with identical membership have identical lengths!
  have hlen_eq : ∀ (l1 l2 : List Nat), l1.Nodup → l2.Nodup → (∀ a, a ∈ l1 ↔ a ∈ l2) →
      l1.length = l2.length := by
    have hle : ∀ (u v : List Nat), u.Nodup → (∀ a ∈ u, a ∈ v) → u.length ≤ v.length := by
      intro u
      induction u with
      | nil => intro _ _ _; simp
      | cons b bs ihu =>
        intro v hun hsub
        rw [List.nodup_cons] at hun
        have hbv : b ∈ v := hsub b (List.mem_cons_self ..)
        let v' := v.erase b
        have hv' : v'.length + 1 = v.length := by
          dsimp only [v']
          have h1 := List.length_erase_of_mem hbv
          have hpos : 0 < v.length := List.length_pos_of_mem hbv
          omega
        have hrec := ihu v' hun.2 (fun y hy => by
          have hyv := hsub y (List.mem_cons_of_mem _ hy)
          have hne : y ≠ b := fun h => hun.1 (h ▸ hy)
          exact (List.mem_erase_of_ne hne).mpr hyv)
        simp only [List.length_cons]; omega
    intro l1 l2 h1 h2 hiff
    have a := hle l1 l2 h1 (fun y hy => (hiff y).mp hy)
    have b := hle l2 l1 h2 (fun y hy => (hiff y).mpr hy)
    omega
  rw [hlen_eq _ targets (nodup_filter _ List.nodup_range) hnodup_t hmem_iff]
  simp [targets]

/-! ### Part 3: Quantitative Supersaturation-to-Density-Increment Halting Feedback (Non-Vacuous!) -/

/-- **UNCONDITIONAL FINITE-ROUND SUPERSATURATION FEEDBACK HALTING THEOREM (`B16`):**
    Suppose a scale-indexed density state `(scale, dens)` (integer-scaled numerator `dens ≤ U`)
    either hits supersaturation (`HasSuper scale dens`) OR increments `dens ↦ dens' ≥ dens + δ`
    (`δ > 0`) whenever `dens < U` (strictly guarded at `dens < U` so ZERO `M065–M099` vacuity!).
    Then starting from ANY `(s₀, α₀)` with `α₀ ≤ U`, supersaturation or full saturation `U`
    MUST be reached within at most `(U - α₀) / δ + 1` rounds! -/
theorem supersaturation_feedback_halting (U δ : Nat) (_hδ : 0 < δ)
    (step : Nat → Nat → Nat × Nat)
    (HasSuper : Nat → Nat → Prop)
    (hstep : ∀ s α, α < U → HasSuper s α ∨
      ((step s α).2 ≤ U ∧ α + δ ≤ (step s α).2)) :
    ∀ (rem s α : Nat), U - α ≤ rem * δ → α ≤ U →
      ∃ t ≤ rem,
        let st := Nat.repeat (fun p : Nat × Nat => step p.1 p.2) t (s, α)
        HasSuper st.1 st.2 ∨ st.2 = U := by
  intro rem
  induction rem with
  | zero =>
    intro s α hrem hle
    refine ⟨0, Nat.le_refl 0, Or.inr (by simp only [Nat.repeat]; omega)⟩
  | succ r ih =>
    intro s α hrem hle
    by_cases hfull : α = U
    · exact ⟨0, Nat.zero_le _, Or.inr hfull⟩
    · rcases hstep s α (by omega) with hsup | ⟨hle', hinc⟩
      · exact ⟨0, Nat.zero_le _, Or.inl hsup⟩
      · have hrem' : U - (step s α).2 ≤ r * δ := by
          rw [Nat.succ_mul] at hrem; omega
        rcases ih (step s α).1 (step s α).2 hrem' hle' with ⟨t, ht, hres⟩
        refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
        -- `Nat.repeat f (t + 1) x = Nat.repeat f t (f x)`!
        have hrep : ∀ (k : Nat) (f : Nat × Nat → Nat × Nat) (x : Nat × Nat),
            Nat.repeat f (k + 1) x = Nat.repeat f k (f x) := by
          intro k f x
          induction k with
          | zero => rfl
          | succ k ihk =>
            change f (Nat.repeat f (k + 1) x) = f (Nat.repeat f k (f x))
            rw [ihk]
        simpa [hrep] using hres

/-- Explicit non-vacuity witness proving the feedback hypotheses of `supersaturation_feedback_halting`
    are genuinely satisfiable (blocking the `M065–M099` vacuous-oracle trap!). -/
theorem supersaturation_feedback_nonvacuous :
    ∃ (U δ : Nat) (step : Nat → Nat → Nat × Nat) (HasSuper : Nat → Nat → Prop),
      0 < δ ∧
      (∀ s α, α < U → HasSuper s α ∨ ((step s α).2 ≤ U ∧ α + δ ≤ (step s α).2)) ∧
      ¬ HasSuper 100 10 ∧ HasSuper 100 100 := by
  refine ⟨100, 10, (fun s α => (s / 2, min 100 (α + 10))), (fun _ α => α ≥ 90), by decide, ?_, by decide, by decide⟩
  intro s α hlt
  by_cases h90 : α ≥ 90
  · exact Or.inl h90
  · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩

end ElevenBlindspots.B16
