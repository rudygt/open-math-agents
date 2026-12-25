import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R3
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.LucasLehmer

/-!
Verification of the finite interval of odd primes through 127.
The division into special and non-special exponents extends the R2.H1
argument of @bigdegenenergy. Lucas certificates are checked in Lean.
-/
-- Credit: @RGerhardt-Pressmind
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Mersenne.new_mersenne_conjecture.variants.prime.R2.H1.lean

open Mersenne

private def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => ((residue p a k (n/2))^2 * a^(n%2)) % p

private theorem residue_eq (p a k n : ℕ) (h : n < 2^k) :
    (residue p a k n : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by norm_num at h; omega
    simp [residue, this]
  | succ k ih =>
    rw [pow_succ] at h
    rw [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih _ (by omega), ← pow_mul, ← pow_add, show n/2*2+n%2=n by omega]

private theorem certified (p a k : ℕ) (h : p < 2^k)
    (h₁ : residue p a k (p-1) % p = 1 % p)
    (h₂ : ∀ q : ℕ, q.Prime → q ∣ p-1 → residue p a k ((p-1)/q) % p ≠ 1 % p) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← residue_eq p a k _ (by omega), ← Nat.cast_one (R := ZMod p)]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h₁
  · intro q hq hd
    rw [← residue_eq p a k _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)),
        ← Nat.cast_one (R := ZMod p)]
    exact fun he => h₂ q hq hd ((ZMod.natCast_eq_natCast_iff' _ _ _).mp he)

private theorem divisor_cases {q : ℕ} (hq : q.Prime) (P : ℕ → Prop)
    (D : List ℕ) (hd : q ∣ D.prod) (hD : ∀ t ∈ D, Nat.Prime t ∧ P t) : P q := by
  induction D with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons r rs ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h | h
    · obtain ⟨hr, hP⟩ := hD r (by simp)
      rwa [(Nat.prime_dvd_prime_iff_eq hq hr).mp h]
    · exact ih h (fun t ht => hD t (List.mem_cons_of_mem _ ht))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem prime_77158673929 : Nat.Prime 77158673929 := by
  apply certified _ 11 37 (by decide) (by decide +kernel)
  intro q hq hd
  refine divisor_cases hq (fun t => residue 77158673929 11 37 ((77158673929-1)/t) % 77158673929 ≠ 1 % 77158673929)
    [2, 2, 2, 3, 3, 3, 7, 73, 699053] (by rw [show List.prod ([2, 2, 2, 3, 3, 3, 7, 73, 699053] : List ℕ) = 77158673929-1 by decide]; exact hd) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, by decide +kernel⟩
  all_goals norm_num

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem prime_715827883 : Nat.Prime 715827883 := by
  apply certified _ 5 30 (by decide) (by decide +kernel)
  intro q hq hd
  refine divisor_cases hq (fun t => residue 715827883 5 30 ((715827883-1)/t) % 715827883 ≠ 1 % 715827883)
    [2, 3, 7, 11, 31, 151, 331] (by rw [show List.prod ([2, 3, 7, 11, 31, 151, 331] : List ℕ) = 715827883-1 by decide]; exact hd) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, by decide +kernel⟩
  all_goals norm_num

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem prime_768614336404564651 : Nat.Prime 768614336404564651 := by
  apply certified _ 3 60 (by decide) (by decide +kernel)
  intro q hq hd
  refine divisor_cases hq (fun t => residue 768614336404564651 3 60 ((768614336404564651-1)/t) % 768614336404564651 ≠ 1 % 768614336404564651)
    [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by rw [show List.prod ([2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] : List ℕ) = 768614336404564651-1 by decide]; exact hd) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, by decide +kernel⟩
  all_goals norm_num

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem prime_56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 := by
  apply certified _ 3 126 (by decide) (by decide +kernel)
  intro q hq hd
  refine divisor_cases hq (fun t => residue 56713727820156410577229101238628035243 3 126 ((56713727820156410577229101238628035243-1)/t) % 56713727820156410577229101238628035243 ≠ 1 % 56713727820156410577229101238628035243)
    [2, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929] (by rw [show List.prod ([2, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929] : List ℕ) = 56713727820156410577229101238628035243-1 by decide]; exact hd) ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, by decide +kernel⟩
  all_goals first | exact prime_77158673929 | norm_num

private theorem ordinary {p : ℕ} (h : p ≤ 127)
    (test : ∀ k : Fin 8, p ≠ 2^k.val + 1 ∧ p ≠ 2^k.val - 1 ∧
        p ≠ 4^k.val + 3 ∧ p ≠ 4^k.val - 3) : ¬ Mersenne.Nat.IsSpecialForm p := by
  rintro ⟨k, hk⟩
  by_cases hk' : k < 8
  · obtain ⟨ha,hb,hc,hd⟩ := test ⟨k,hk'⟩
    exact hk.elim ha (fun h => h.elim hb (fun h => h.elim hc hd))
  · have h₂ : (2 : ℕ)^8 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have h₄ : (4 : ℕ)^8 ≤ 4^k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h₂ h₄
    omega

private theorem both {p : ℕ} (hs : Mersenne.Nat.IsSpecialForm p)
    (hm : (mersenne p).Prime) (hw : Nat.Prime ((2^p+1)/3)) (ho : Odd p) :
    NewMersenneConjectureStatement p :=
  ⟨fun _ => hs, fun _ => ⟨ho,hw⟩, fun _ => hm⟩

private theorem noM {p : ℕ} (hs : ¬ Mersenne.Nat.IsSpecialForm p)
    (hm : ¬ (mersenne p).Prime) : NewMersenneConjectureStatement p :=
  ⟨fun h => (hm h.1).elim, fun h => (hs h.2).elim, fun h => (hs h.2).elim⟩

private theorem noW {p : ℕ} (hs : ¬ Mersenne.Nat.IsSpecialForm p)
    (hw : ¬ Nat.Prime ((2^p+1)/3)) : NewMersenneConjectureStatement p :=
  ⟨fun h => (hw h.2.2).elim, fun h => (hs h.2).elim, fun h => (hs h.2).elim⟩

private theorem noL {p : ℕ}
    (hs : ¬ Mersenne.Nat.IsSpecialForm p := by exact ordinary (by decide) (by decide +kernel))
    (hl : ¬ LucasLehmerTest p := by norm_num) (h3 : 3 ≤ p := by decide) :
    NewMersenneConjectureStatement p :=
  noM hs fun h => hl (lucas_lehmer_necessity _ h3 h)

private theorem bothL {p : ℕ} (hs : Mersenne.Nat.IsSpecialForm p)
    (hw : Nat.Prime ((2^p+1)/3) := by norm_num) (hl : LucasLehmerTest p := by norm_num) (h1 : 1 < p := by decide)
    (ho : Odd p := by norm_num [Nat.odd_iff]) : NewMersenneConjectureStatement p :=
  both hs (lucas_lehmer_sufficiency _ h1 hl) hw ho

private theorem small67 : NewMersenneConjectureStatement 67 := by
  have hm : ¬(mersenne 67).Prime := fun h =>
    (by norm_num : ¬ LucasLehmerTest 67) (lucas_lehmer_necessity _ (by decide) h)
  have hw : ¬Nat.Prime ((2^67+1)/3) :=
    Nat.not_prime_of_dvd_of_ne (m := 7327657) (by decide) (by decide) (by decide)
  exact ⟨fun h => (hm h.1).elim, fun h => (hm h.1).elim, fun h => (hw h.1.2).elim⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R3.H1 := by
  intro p hp ho hb
  have hlo := hp.two_le
  interval_cases p <;> norm_num at hp <;> norm_num [Nat.odd_iff] at ho
  · exact bothL ⟨1, by norm_num⟩
  · exact bothL ⟨2, by norm_num⟩
  · exact bothL ⟨3, by norm_num⟩
  · exact noL
  · exact bothL ⟨2, by norm_num⟩
  · exact bothL ⟨4, by norm_num⟩
  · exact bothL ⟨2, by norm_num⟩
  · exact noL
  · exact noL
  · exact bothL ⟨5, by norm_num⟩ prime_715827883
  · exact noL
  · exact noL
  · exact noL
  · exact noL
  · exact noL
  · exact noL
  · exact bothL ⟨3, by norm_num⟩ prime_768614336404564651
  · exact small67
  · exact noL
  · exact noL
  · exact noL
  · exact noL
  · exact noW (ordinary (by decide) (by decide +kernel))
      (Nat.not_prime_of_dvd_of_ne (m := 179) (by decide) (by decide) (by decide))
  · exact noL
  · exact noL
  · exact noL
  · exact noW (ordinary (by decide) (by decide +kernel))
      (Nat.not_prime_of_dvd_of_ne (m := 643) (by decide) (by decide) (by decide))
  · exact noL
  · exact noL
  · exact bothL ⟨7, by norm_num⟩ prime_56713727820156410577229101238628035243
