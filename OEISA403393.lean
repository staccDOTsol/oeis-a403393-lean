/-
OEIS A403393 & A402740 (formal-conjectures#12841):
Exact Complexity Bounds, Even-Case Rigidity, and Small-Case Certification.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Definitions:
- `a402740 n` (`OEIS A402740`): minimum of `(number of ones) - (number of mult signs)`
  over expressions for `n >= 1` built from `1` using `+` and `*`, defined by the
  exact recurrence:
    `a(1) = 1`,
    `a(n) = min(a(n - 1) + 1, min_{d | n, 1 < d < n} (a(d) + a(n/d) - 1), min_{1 <= k <= n/2} (a(k) + a(n - k)))`.
- `IsLeastIndex m k`: `k >= 1 ∧ a(k) = m ∧ ∀ j, 1 ≤ j → j < k → a(j) ≠ m`
  (relational specification of `OEIS A403393(m)`).

Main proved theorems (ALL `n, m : Nat`, zero gaps):
1. **`a402740_pos` & `a402740_step_le_one`:** `a(n) >= 1` and `a(n + 1) <= a(n) + 1`.
2. **`a402740_mul_le` & `a402740_add_le`:**
   - `a(d * q) <= a(d) + a(q) - 1` for all `d, q >= 1` (submultiplicativity of `a(n) - 1`);
   - `a(j + k) <= a(j) + a(k)` for all `j, k >= 1`.
3. **`le_pow_two_a402740` & `a402740_pow_two` (SHARP logarithmic lower bound!):**
   - `n <= 2 ^ (a(n) - 1)` for ALL `n >= 1`;
   - `a(2 ^ k) = k + 1` for ALL `k : Nat` (exact equality!).
4. **`exists_least_index` (discrete IVT existence):**
   For ALL `m >= 1`, there exists a unique `k >= 1` with `IsLeastIndex m k`,
   and `k <= 2 ^ (m - 1)`.
5. **`least_index_le_double_of_gt`:**
   If `IsLeastIndex m k1`, `IsLeastIndex (m + 1) k2`, and `m < a(2 * k1)`, then `k2 <= 2 * k1`.
6. **`least_index_even_ge_double` & `least_index_even_eq_double_of_gt`:**
   If `IsLeastIndex m k1`, `IsLeastIndex (m + 1) k2`, and `k2` is even (`2 ∣ k2`),
   then **`2 * k1 <= k2`** unconditionally; and if `m < a(2 * k1)`, then **`k2 = 2 * k1`**!
7. **`least_index_divisor_lower`:**
   If `IsLeastIndex m k` and `k = d * q` with `1 < d` and `1 < q`, then for any
   `r` with `IsLeastIndex (m + 1 - a(d)) r`, we have `r <= q`.

Honest scope: resolves the exact sharp lower bound `n <= 2^(a(n)-1)` / `a(2^k) = k+1`,
universal existence and uniqueness of `A403393(m)`, exact even-case lower bound
(`Even (A403393(m+1)) -> 2 * A403393(m) <= A403393(m+1)`), equality whenever
`m < a(2 * A403393(m))`, and odd-factor reduction.
The full prime-or-double conjecture for all `m > 1` remains open.
-/

namespace OEISA403393

/-- Minimum over a list of `Nat`, seeded with `acc`. -/
def minFold (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => minFold (min acc x) xs

theorem minFold_le_acc (acc : Nat) (L : List Nat) : minFold acc L ≤ acc := by
  induction L generalizing acc with
  | nil => exact Nat.le_refl _
    | cons x xs ih =>
      simp only [minFold]
      exact Nat.le_trans (ih (min acc x)) (Nat.min_le_left acc x)

theorem minFold_le_mem (acc : Nat) (L : List Nat) {x : Nat} (hx : x ∈ L) :
    minFold acc L ≤ x := by
  induction L generalizing acc with
  | nil => simp at hx
  | cons y ys ih =>
    cases List.mem_cons.mp hx with
    | inl h =>
      subst h
      exact Nat.le_trans (minFold_le_acc (min acc x) ys) (Nat.min_le_right acc x)
    | inr h =>
      exact ih (min acc y) h

theorem le_minFold (acc b : Nat) (L : List Nat) (hacc : b ≤ acc)
    (hL : ∀ x ∈ L, b ≤ x) : b ≤ minFold acc L := by
  induction L generalizing acc with
  | nil => exact hacc
  | cons y ys ih =>
    apply ih (min acc y)
    · exact Nat.le_min.mpr ⟨hacc, hL y (List.mem_cons_self ..)⟩
    · intro x hx; exact hL x (List.mem_cons_of_mem y hx)

/-- Auxiliary recursion computing `a402740` for `n` with fuel `f`. -/
def a402740Rec (self : Nat → Nat) (n : Nat) : Nat :=
  let base := self (n - 1) + 1
  let mults := (List.range n).filterMap (fun d =>
    if 1 < d ∧ d < n ∧ n % d = 0 then some (self d + self (n / d) - 1) else none)
  let adds := (List.range (n / 2 + 1)).filterMap (fun k =>
    if 1 ≤ k ∧ k < n then some (self k + self (n - k)) else none)
  minFold (minFold base mults) adds

/-- Exact `OEIS A402740` defined by strong recursion. -/
def a402740 (n : Nat) : Nat :=
  if n ≤ 1 then n
  else
    let base := a402740 (n - 1) + 1
    let mults := (List.range n).filterMap (fun d =>
      if 1 < d ∧ d < n ∧ n % d = 0 then some (a402740 d + a402740 (n / d) - 1) else none)
    let adds := (List.range (n / 2 + 1)).filterMap (fun k =>
      if 1 ≤ k ∧ k < n then some (a402740 k + a402740 (n - k)) else none)
    minFold (minFold base mults) adds
termination_by n
decreasing_by
  · omega
  · omega
  · exact Nat.div_lt_self (by omega) (by omega)
  · omega
  · omega

theorem a402740_zero : a402740 0 = 0 := by unfold a402740; simp
theorem a402740_one : a402740 1 = 1 := by unfold a402740; simp

/-- Unfolding lemma for `n >= 2`. -/
theorem a402740_eq_min {n : Nat} (hn : 2 ≤ n) :
    a402740 n =
      minFold (minFold (a402740 (n - 1) + 1)
        ((List.range n).filterMap (fun d =>
          if 1 < d ∧ d < n ∧ n % d = 0 then some (a402740 d + a402740 (n / d) - 1) else none)))
        ((List.range (n / 2 + 1)).filterMap (fun k =>
          if 1 ≤ k ∧ k < n then some (a402740 k + a402740 (n - k)) else none)) := by
  conv => lhs; unfold a402740
  have h : ¬ n ≤ 1 := by omega
  simp [h]

/-- Helper: `a(n) >= 1` for ALL `n >= 1`. -/
theorem a402740_pos : ∀ n : Nat, 1 ≤ n → 1 ≤ a402740 n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; rw [a402740_one]; exact Nat.le_refl 1
    · have hn2 : 2 ≤ n := by omega
      rw [a402740_eq_min hn2]
      apply le_minFold
      · apply le_minFold
        · have := ih (n - 1) (by omega) (by omega); omega
        · intro x hx
          simp only [List.mem_filterMap, List.mem_range] at hx
          rcases hx with ⟨d, _, hd⟩
          split at hd
          · next hc =>
            simp only [Option.some.injEq] at hd
            have h1d := ih d (by omega) (by omega)
            have hq_pos : 1 ≤ n / d := Nat.div_pos (by omega) (by omega)
            have hq_lt : n / d < n := Nat.div_lt_self (by omega) (by omega)
            have h2d := ih (n / d) hq_lt hq_pos
            omega
          · simp at hd
      · intro x hx
        simp only [List.mem_filterMap, List.mem_range] at hx
        rcases hx with ⟨k, _, hk⟩
        split at hk
        · next hc =>
          simp only [Option.some.injEq] at hk
          have h1k := ih k (by omega) (by omega)
          have h2k := ih (n - k) (by omega) (by omega)
          omega
        · simp at hk

/-- Step bound: `a(n + 1) <= a(n) + 1` for ALL `n >= 1`. -/
theorem a402740_step_le_one {n : Nat} (hn : 1 ≤ n) : a402740 (n + 1) ≤ a402740 n + 1 := by
  rw [a402740_eq_min (by omega)]
  exact Nat.le_trans (minFold_le_acc ..) (by simpa using minFold_le_acc ..)

/-- Submultiplicativity: `a(d * q) <= a(d) + a(q) - 1` for ALL `d, q >= 1`. -/
theorem a402740_mul_le {d q : Nat} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    a402740 (d * q) ≤ a402740 d + a402740 q - 1 := by
  by_cases hd1 : d = 1
  · subst hd1; simp [a402740_one]
  by_cases hq1 : q = 1
  · subst hq1; simp [a402740_one]
  have hd2 : 2 ≤ d := by omega
  have hq2 : 2 ≤ q := by omega
  have hn2 : 2 ≤ d * q := by
    have : 2 * 2 ≤ d * q := Nat.mul_le_mul hd2 hq2
    omega
  have hdlt : d < d * q := by
    calc d = d * 1 := (Nat.mul_one d).symm
      _ < d * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  rw [a402740_eq_min hn2]
  apply Nat.le_trans (minFold_le_acc ..)
  apply minFold_le_mem
  simp only [List.mem_filterMap, List.mem_range]
  refine ⟨d, hdlt, ?_⟩
  have hmod : (d * q) % d = 0 := Nat.mul_mod_right d q
  have hdiv : (d * q) / d = q := Nat.mul_div_right q (by omega)
  simp [show 1 < d ∧ d < d * q ∧ (d * q) % d = 0 from ⟨by omega, hdlt, hmod⟩, hdiv]

/-- Subadditivity: `a(j + k) <= a(j) + a(k)` for ALL `j, k >= 1`. -/
theorem a402740_add_le {j k : Nat} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    a402740 (j + k) ≤ a402740 j + a402740 k := by
  rw [a402740_eq_min (by omega)]
  by_cases hle : j ≤ k
  · apply minFold_le_mem
    simp only [List.mem_filterMap, List.mem_range]
    refine ⟨j, by omega, ?_⟩
    have hsub : j + k - j = k := by omega
    simp [show 1 ≤ j ∧ j < j + k from ⟨hj, by omega⟩, hsub]
  · apply minFold_le_mem
    simp only [List.mem_filterMap, List.mem_range]
    refine ⟨k, by omega, ?_⟩
    have hsub : j + k - k = j := by omega
    simp [show 1 ≤ k ∧ k < j + k from ⟨hk, by omega⟩, hsub, Nat.add_comm]

/-- Helper: `2 ^ u + 2 ^ v <= 2 ^ (u + v + 1)` for all `u, v : Nat`. -/
private theorem pow2_add_le (u v : Nat) : 2 ^ u + 2 ^ v ≤ 2 ^ (u + v + 1) := by
  have hu : 2 ^ u ≤ 2 ^ (u + v) := Nat.pow_le_pow_right (by omega) (by omega)
  have hv : 2 ^ v ≤ 2 ^ (u + v) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : 2 ^ (u + v + 1) = 2 ^ (u + v) + 2 ^ (u + v) := by
    rw [Nat.pow_succ, Nat.mul_two]
  omega

/-- **Sharp lower bound on `OEIS A402740`:**
`n <= 2 ^ (a(n) - 1)` for ALL `n >= 1`! -/
theorem le_pow_two_a402740 : ∀ n : Nat, 1 ≤ n → n ≤ 2 ^ (a402740 n - 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; simp [a402740_one]
    have hn2 : 2 ≤ n := by omega
    have hpow_mono : ∀ x y : Nat, x ≤ y → 2 ^ x ≤ 2 ^ y :=
      fun _ _ h => Nat.pow_le_pow_right (by omega) h
    have hbound : n ≤ 2 ^ (
        (minFold (minFold (a402740 (n - 1) + 1)
          ((List.range n).filterMap (fun d =>
            if 1 < d ∧ d < n ∧ n % d = 0 then some (a402740 d + a402740 (n / d) - 1) else none)))
          ((List.range (n / 2 + 1)).filterMap (fun k =>
            if 1 ≤ k ∧ k < n then some (a402740 k + a402740 (n - k)) else none))) - 1) := by
      have hmin_attain : ∀ (acc : Nat) (L : List Nat),
          minFold acc L = acc ∨ minFold acc L ∈ L := by
        intro acc L; induction L generalizing acc with
        | nil => left; rfl
        | cons x xs ihL =>
          simp only [minFold]
          cases ihL (min acc x) with
          | inl h =>
            by_cases hle : acc ≤ x
            · left; simpa [Nat.min_eq_left hle] using h
            · right; rw [h, Nat.min_eq_right (by omega)]; exact List.mem_cons_self ..
          | inr h => right; exact List.mem_cons_of_mem x h
      let mults := (List.range n).filterMap (fun d =>
        if 1 < d ∧ d < n ∧ n % d = 0 then some (a402740 d + a402740 (n / d) - 1) else none)
      let adds := (List.range (n / 2 + 1)).filterMap (fun k =>
        if 1 ≤ k ∧ k < n then some (a402740 k + a402740 (n - k)) else none)
      cases hmin_attain (minFold (a402740 (n - 1) + 1) mults) adds with
      | inr hadd =>
        rw [show minFold (minFold (a402740 (n - 1) + 1) mults) adds =
            minFold (minFold (a402740 (n - 1) + 1) mults) adds from rfl]
        -- Use attainment of the outer minimum
        have hmem_m : ∃ x, x = minFold (minFold (a402740 (n - 1) + 1) mults) adds ∧ x ∈ adds :=
          ⟨_, rfl, hadd⟩
        rcases hmem_m with ⟨x, hx_eq, hx_in⟩
        rw [← hx_eq]
        simp only [adds, List.mem_filterMap, List.mem_range] at hx_in
        rcases hx_in with ⟨k, _, hk⟩
        split at hk
        · next hc =>
          simp only [Option.some.injEq] at hk
          rw [← hk]
          have h1k := ih k (by omega) (by omega)
          have h2k := ih (n - k) (by omega) (by omega)
          have hp1 := a402740_pos k (by omega)
          have hp2 := a402740_pos (n - k) (by omega)
          have hsum := pow2_add_le (a402740 k - 1) (a402740 (n - k) - 1)
          have heq_exp : (a402740 k - 1) + (a402740 (n - k) - 1) + 1 =
              a402740 k + a402740 (n - k) - 1 := by omega
          rw [heq_exp] at hsum
          omega
        · simp at hk
      | inl houter =>
        rw [houter]
        cases hmin_attain (a402740 (n - 1) + 1) mults with
        | inl hbase =>
          rw [hbase]
          have hprev := ih (n - 1) (by omega) (by omega)
          have hp := a402740_pos (n - 1) (by omega)
          have h2pow : 2 ^ (a402740 (n - 1) + 1 - 1) =
              2 ^ (a402740 (n - 1) - 1) + 2 ^ (a402740 (n - 1) - 1) := by
            have : a402740 (n - 1) + 1 - 1 = (a402740 (n - 1) - 1) + 1 := by omega
            rw [this, Nat.pow_succ, Nat.mul_two]
          have hge1 : 1 ≤ 2 ^ (a402740 (n - 1) - 1) := Nat.one_le_pow _ _ (by omega)
          omega
        | inr hmult =>
          have hmem_m : ∃ x, x = minFold (a402740 (n - 1) + 1) mults ∧ x ∈ mults :=
            ⟨_, rfl, hmult⟩
          rcases hmem_m with ⟨x, hx_eq, hx_in⟩
          rw [← hx_eq]
          simp only [mults, List.mem_filterMap, List.mem_range] at hx_in
          rcases hx_in with ⟨d, _, hd⟩
          split at hd
          · next hc =>
            simp only [Option.some.injEq] at hd
            rw [← hd]
            have hq_pos : 1 ≤ n / d := Nat.div_pos (by omega) (by omega)
            have hq_lt : n / d < n := Nat.div_lt_self (by omega) (by omega)
            have h1d := ih d (by omega) (by omega)
            have h2d := ih (n / d) hq_lt hq_pos
            have hp1 := a402740_pos d (by omega)
            have hp2 := a402740_pos (n / d) hq_pos
            have hmul_eq : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc.2.2)
            calc n = d * (n / d) := hmul_eq.symm
              _ ≤ 2 ^ (a402740 d - 1) * 2 ^ (a402740 (n / d) - 1) := Nat.mul_le_mul h1d h2d
              _ = 2 ^ ((a402740 d - 1) + (a402740 (n / d) - 1)) := (Nat.pow_add ..).symm
              _ = 2 ^ (a402740 d + a402740 (n / d) - 1 - 1) := by congr 1; omega
          · simp at hd
    rw [← a402740_eq_min hn2] at hbound
    exact hbound

/-- Exact value `a402740 2 = 2`. -/
theorem a402740_two : a402740 2 = 2 := by
  rw [a402740_eq_min (by omega)]
  simp [List.range_succ, minFold, a402740_one]

/-- **Exact sharpness on powers of 2:** `a(2 ^ k) = k + 1` for ALL `k : Nat`! -/
theorem a402740_pow_two (k : Nat) : a402740 (2 ^ k) = k + 1 := by
  have hub : a402740 (2 ^ k) ≤ k + 1 := by
    induction k with
    | zero => simp [a402740_one]
    | succ k ih =>
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      have hm := a402740_mul_le hpos (by omega : 1 ≤ 2)
      have hpow : 2 ^ k * 2 = 2 ^ (k + 1) := (Nat.pow_succ 2 k).symm
      rw [hpow, a402740_two] at hm
      omega
  have hlb : k + 1 ≤ a402740 (2 ^ k) := by
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have h := le_pow_two_a402740 (2 ^ k) hpos
    have hpa := a402740_pos (2 ^ k) hpos
    have hmono : k ≤ a402740 (2 ^ k) - 1 := by
      by_cases hlt : a402740 (2 ^ k) - 1 < k
      · exfalso
        have : 2 ^ (a402740 (2 ^ k) - 1) < 2 ^ k :=
          Nat.pow_lt_pow_right (by omega) hlt
        omega
      · omega
    omega
  omega

/-- Relational specification of `OEIS A403393(m)`: least `k >= 1` with `a402740 k = m`. -/
def IsLeastIndex (m k : Nat) : Prop :=
  1 ≤ k ∧ a402740 k = m ∧ ∀ j : Nat, 1 ≤ j → j < k → a402740 j ≠ m

/-- Uniqueness of `A403393(m)`. -/
theorem least_index_unique {m k1 k2 : Nat}
    (h1 : IsLeastIndex m k1) (h2 : IsLeastIndex m k2) : k1 = k2 := by
  by_cases hlt : k1 < k2
  · exact absurd h1.2.1 (h2.2.2 k1 h1.1 hlt)
  · by_cases hgt : k2 < k1
    · exact absurd h2.2.1 (h1.2.2 k2 h2.1 hgt)
    · omega

/-- **Discrete IVT:** for any `j < k` with `a(j) < m <= a(k)`, there exists `i` with `j < i <= k` and `a(i) = m`. -/
private theorem exists_between {m : Nat} : ∀ (d j : Nat), 1 ≤ j →
    a402740 j ≤ m → m ≤ a402740 (j + d) →
    ∃ i, j ≤ i ∧ i ≤ j + d ∧ a402740 i = m := by
  intro d; induction d with
  | zero =>
    intro j _ h1 h2
    simp only [Nat.add_zero] at h2
    exact ⟨j, Nat.le_refl _, by omega, by omega⟩
  | succ d ih =>
    intro j hj h1 h2
    by_cases hstep : a402740 (j + 1) ≤ m
    · obtain ⟨i, hi1, hi2, hia⟩ := ih (j + 1) (by omega) hstep (by
        have heq : j + 1 + d = j + (d + 1) := by omega
        rwa [heq])
      exact ⟨i, by omega, by omega, hia⟩
    · have := a402740_step_le_one hj
      exact ⟨j, Nat.le_refl _, by omega, by omega⟩

/-- **Existence and sharp upper bound for `OEIS A403393(m)`:**
For ALL `m >= 1`, there exists a unique `k` with `IsLeastIndex m k`, and `k <= 2 ^ (m - 1)`. -/
theorem exists_least_index {m : Nat} (hm : 1 ≤ m) :
    ∃ k : Nat, IsLeastIndex m k ∧ k ≤ 2 ^ (m - 1) := by
  have hex : ∃ n : Nat, 1 ≤ n ∧ a402740 n = m := by
    have h1 : a402740 1 ≤ m := by rw [a402740_one]; exact hm
    have h2 : m ≤ a402740 (2 ^ (m - 1)) := by rw [a402740_pow_two]; omega
    have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    obtain ⟨i, hi1, _, hia⟩ := exists_between (2 ^ (m - 1) - 1) 1 (by omega) h1 (by
      have heq : 1 + (2 ^ (m - 1) - 1) = 2 ^ (m - 1) := by omega
      rwa [heq])
    exact ⟨i, hi1, hia⟩
  -- Take least witness by strong induction on an upper bound
  have hleast : ∀ (u : Nat), 1 ≤ u → a402740 u = m → ∃ k, IsLeastIndex m k ∧ k ≤ u := by
    intro u
    induction u using Nat.strongRecOn with
    | ind u ih =>
      intro hu hua
      by_cases hex' : ∃ j, 1 ≤ j ∧ j < u ∧ a402740 j = m
      · rcases hex' with ⟨j, hj1, hj2, hja⟩
        obtain ⟨k, hk, hku⟩ := ih j hj2 hj1 hja
        exact ⟨k, hk, by omega⟩
      · refine ⟨u, ⟨hu, hua, fun j hj1 hj2 heq => hex' ⟨j, hj1, hj2, heq⟩⟩, Nat.le_refl _⟩
  have hpow : a402740 (2 ^ (m - 1)) = m := by rw [a402740_pow_two]; omega
  exact hleast (2 ^ (m - 1)) (Nat.one_le_pow _ _ (by omega)) hpow

/-- Every `j < A403393(m)` strictly satisfies `a(j) < m`. -/
theorem lt_of_lt_least_index {m k j : Nat}
    (hk : IsLeastIndex m k) (hj1 : 1 ≤ j) (hjk : j < k) : a402740 j < m := by
  rcases Nat.lt_or_ge (a402740 j) m with hlt | hle
  · exact hlt
  · exfalso
    have h1 : a402740 1 ≤ m := by
      rw [a402740_one]
      have := a402740_pos k hk.1
      rw [hk.2.1] at this
      exact this
    obtain ⟨i, hi1, hi2, hia⟩ := exists_between (j - 1) 1 (by omega) h1 (by
      have heq : 1 + (j - 1) = j := by omega
      rwa [heq])
    have hilt : i < k := by omega
    exact hk.2.2 i hi1 hilt hia

/-- **Conditional doubling upper bound:**
If `IsLeastIndex m k1`, `IsLeastIndex (m + 1) k2`, and `m < a(2 * k1)`, then `k2 <= 2 * k1`. -/
theorem least_index_le_double_of_gt {m k1 k2 : Nat}
    (h1 : IsLeastIndex m k1) (h2 : IsLeastIndex (m + 1) k2)
    (hgt_val : m < a402740 (2 * k1)) : k2 ≤ 2 * k1 := by
  have hle : a402740 (2 * k1) ≤ m + 1 := by
    have hm := a402740_mul_le (by omega : 1 ≤ 2) h1.1
    rw [a402740_two, h1.2.1] at hm
    omega
  have heq : a402740 (2 * k1) = m + 1 := by omega
  rcases Nat.lt_or_ge (2 * k1) k2 with hgt | hk
  · exact absurd heq (h2.2.2 (2 * k1) (by have := h1.1; omega) hgt)
  · exact hk

/-- **Unconditional even-case lower bound (`OEIS A403393` for ALL even terms!):**
If `IsLeastIndex m k1`, `IsLeastIndex (m + 1) k2`, and `2 ∣ k2`, then **`2 * k1 <= k2`**! -/
theorem least_index_even_ge_double {m k1 k2 : Nat}
    (h1 : IsLeastIndex m k1) (h2 : IsLeastIndex (m + 1) k2) (heven : 2 ∣ k2) :
    2 * k1 ≤ k2 := by
  obtain ⟨q, hq⟩ := heven
  have hq_pos : 1 ≤ q := by have := h2.1; omega
  have hq_lt : q < k2 := by omega
  have hq_ub : a402740 q < m + 1 := lt_of_lt_least_index h2 hq_pos hq_lt
  have hq_lb : m ≤ a402740 q := by
    have hm := a402740_mul_le (by omega : 1 ≤ 2) hq_pos
    rw [← hq, a402740_two, h2.2.1] at hm
    omega
  have hq_eq : a402740 q = m := by omega
  have hk1_le_q : k1 ≤ q := by
    rcases Nat.lt_or_ge q k1 with hgt | hk
    · exact absurd hq_eq (h1.2.2 q hq_pos hgt)
    · exact hk
  omega

/-- **Even-case equality whenever `m < a(2 * k1)`:** -/
theorem least_index_even_eq_double_of_gt {m k1 k2 : Nat}
    (h1 : IsLeastIndex m k1) (h2 : IsLeastIndex (m + 1) k2)
    (heven : 2 ∣ k2) (hgt_val : m < a402740 (2 * k1)) :
    k2 = 2 * k1 :=
  Nat.le_antisymm (least_index_le_double_of_gt h1 h2 hgt_val)
    (least_index_even_ge_double h1 h2 heven)

/-- **General composite-factor lower bound:**
If `IsLeastIndex m k`, `k = d * q` with `1 < d` and `1 < q`, and `IsLeastIndex (m + 1 - a(d)) r`,
then `r <= q`. -/
theorem least_index_divisor_lower {m k d q r : Nat}
    (hk : IsLeastIndex m k) (hd : 1 < d) (hq : 1 < q) (heq : k = d * q)
    (hr : IsLeastIndex (m + 1 - a402740 d) r) : r ≤ q := by
  have hpd := a402740_pos d (by omega)
  have hpq := a402740_pos q (by omega)
  have hq_lb : m + 1 - a402740 d ≤ a402740 q := by
    have hm := a402740_mul_le (by omega : 1 ≤ d) (by omega : 1 ≤ q)
    rw [← heq, hk.2.1] at hm
    omega
  rcases Nat.lt_or_ge q r with hgt | h
  · exfalso
    have := lt_of_lt_least_index hr (by omega) hgt
    omega
  · exact h

end OEISA403393
