import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3
import Mathlib.NumberTheory.Fermat

/-!
# Fifty additional excluded Fermat levels for the exponent-seven core

For a unitary perfect number with 3 as its only repeated odd prime, of
multiplicity seven, let m be the exponent of two. The fifty listed values
of t cannot satisfy m modulo 2^(t+1) = 2^t. Each rule excludes an infinite
arithmetic progression of exponents m.

The factor candidates come from the source cited by the parent,
https://www.fermatsearch.org/factors/faclist.php.
Repeated squaring verifies each claimed Fermat divisor q. Its prime factors
are one modulo 2^(t+1), and q is smaller than (2^(t+1)+1)^2, proving q prime.
The forced support then violates a shifted-prime square, repeated source,
or the seven-factor budget at three. The imported unitary-balance reductions
supply these structural rules. The nine levels excluded in the parent are
omitted from the list below.
-/

namespace LevelArithmetic

/-- Repeated squaring computes the residue of the Fermat power. -/
def squareSteps (q : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % q
  | t+1, x => squareSteps q t ((x*x) % q)

theorem squareSteps_eq (q t x : ℕ) : squareSteps q t x = x^(2^t) % q := by
  induction t generalizing x with
  | zero => simp [squareSteps]
  | succ t ih =>
    rw [squareSteps, ih, ← Nat.pow_mod, pow_succ, Nat.mul_comm (2^t) 2, pow_mul, sq]

theorem checked_factor {q t : ℕ} (res : (squareSteps q t 2 + 1) % q = 0) :
    q ∣ 2 ^ (2 ^ t) + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [squareSteps_eq] at res
  simpa only [Nat.mod_add_mod] using res

/-- Every prime factor of the divisor is one modulo `2^(t+1)`. Two such
factors would already exceed the listed divisor. -/
theorem prime_of_small_factor {q t : ℕ} (hq : 1 < q) (ho : ¬2 ∣ q)
    (hd : q ∣ 2^(2^t) + 1) (hsmall : q < (2^(t+1) + 1)^2) : q.Prime := by
  by_contra h
  have hp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hp2 : q.minFac ≠ 2 := fun e => ho (e ▸ Nat.minFac_dvd q)
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 ((Nat.minFac_dvd q).trans hd)
  have hk1 : 1 ≤ k := by
    by_contra! hk0
    have he : k = 0 := by omega
    rw [he, zero_mul, zero_add] at hk
    exact hp.ne_one hk
  have hle : 2^(t+1)+1 ≤ q.minFac := by
    have hb := Nat.mul_le_mul_right (2^(t+1)) hk1
    rw [one_mul] at hb
    omega
  have hsq := Nat.pow_le_pow_left hle 2
  exact (Nat.not_lt_of_le (hsq.trans (Nat.minFac_sq_le_self (by omega) h))) hsmall

end LevelArithmetic

namespace SevenLevelExclusion

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)

structure Support (m : ℕ) (P : Finset ℕ) : Prop where
  h5 : 5 ∈ P
  h7 : 7 ∈ P
  h23 : 23 ∈ P
  h137 : 137 ∈ P
  h547 : 547 ∈ P
  seed : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ 2^m+1 → q ∈ P
  child : ∀ {p q : ℕ}, p ∈ P → q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → q ∈ P
  unique : ∀ {p u q : ℕ}, p ∈ P → u ∈ P → q.Prime → q ≠ 2 → q ≠ 3 →
    q ∣ p+1 → q ∣ u+1 → p = u
  square : ∀ {p q : ℕ}, p ∈ P → q.Prime → q ≠ 2 → q ≠ 3 → ¬q*q ∣ p+1
  used547 : ∀ p ∈ P, ¬547 ∣ p+1
  budget : ¬3^8 ∣ ∏ p ∈ P, (p+1)

set_option maxHeartbeats 1000000 in
theorem support {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (hm : 10 ≤ padicValNat 2 n) :
    ∃ P : Finset ℕ, Support (padicValNat 2 n) P := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm ⊢

  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h547d : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547 := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
  have h137 := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547 (by norm_num)
  have h23 := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137 (by norm_num)
  obtain ⟨h5, h7⟩ := ThreeSevenSmall.small_mem hP h3P E (by omega)
  refine ⟨P, h5, h7, h23, h137, h547, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun q hq h2 h3 hd => S2 q hq h2 (hn3 h3) hd
  · exact fun hp hq h2 h3 hd => S1 _ hq h2 (hn3 h3) _ hp hd
  · exact fun hp hu hq h2 h3 hd hd' => S3 _ hq h2 (hn3 h3) _ hp _ hu hd hd'
  · exact fun hp hq h2 h3 => S6 _ hq h2 (hn3 h3) _ hp
  · exact S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
  · exact fun hd => OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.budget_kernel3 hP h3P E
      (Finset.Subset.rfl) (hd.mul_left _)

theorem level_member {m t q : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^t) = 2^t)
    (hq : 3 < q) (ho : ¬2 ∣ q) (hsmall : q < (2^(t+1)+1)^2)
    (res : (LevelArithmetic.squareSteps q t 2 + 1) % q = 0) : q ∈ P := by
  have hd := LevelArithmetic.checked_factor res
  refine C.seed q (LevelArithmetic.prime_of_small_factor (by omega) ho hd hsmall) (by omega) (by omega) ?_
  exact hd.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hm)

theorem budget_of_list {m : ℕ} {P : Finset ℕ} (C : Support m P) (xs : List ℕ)
    (hx : ∀ p ∈ xs, p ∈ P) (hn : xs.Nodup)
    (hd : 6561 ∣ (xs.map (fun p => p+1)).prod) : False := by
  apply C.budget
  have he := List.prod_toFinset (fun p : ℕ => p+1) hn
  rw [← he] at hd
  exact hd.trans (Finset.prod_dvd_prod_of_subset _ _ _ (fun q hq => hx q (List.mem_toFinset.mp hq)))

end SevenLevelExclusion

namespace SevenLevelExclusion

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_21 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^21) = 2^21) : False := by
  have h0 : 4485296422913 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 10487 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (10487 : ℕ) ≠ 137) (C.unique (q := 23) h1 C.h137 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_23 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^23) = 2^23) : False := by
  have h0 : 167772161 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 27962027 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 7541 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply budget_of_list C [5, 23, 137, 167772161, 27962027, 7541] _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact C.h5
  · exact C.h23
  · exact C.h137
  · exact h0
  · exact h1
  · exact h2

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_30 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^30) = 2^30) : False := by
  have h0 : 640126220763137 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 37 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 19 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h3 : 1095981164658689 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 1095981164658689) (C.unique (q := 5) h2 h3 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_38 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^38) = 2^38) : False := by
  have h0 : 6597069766657 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 10243 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 13 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (13 : ℕ) ≠ 6597069766657) (C.unique (q := 7) h2 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_39 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^39) = 2^39) : False := by
  have h0 : 46179488366593 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 263 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (263 : ℕ) ≠ 46179488366593) (C.unique (q := 11) h1 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_52 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^52) = 2^52) : False := by
  have h0 : 1475547810493913550438096961537 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact C.square (q := 7) h0 (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_55 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^55) = 2^55) : False := by
  have h0 : 4179340454199820289 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 11299 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact C.square (q := 5) h1 (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_58 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^58) = 2^58) : False := by
  have h0 : 219055085875300925441 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 1667 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1667 : ℕ) ≠ 219055085875300925441) (C.unique (q := 139) h1 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_65 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^65) = 2^65) : False := by
  have h0 : 357393347081793620781479724788482049 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact C.square (q := 5) h0 (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_73 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^73) = 2^73) : False := by
  have h0 : 188894659314785808547841 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact C.square (q := 7) h0 (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_81 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^81) = 2^81) : False := by
  have h0 : 5241902353849032101525979137 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 13 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (13 : ℕ) ≠ 5241902353849032101525979137) (C.unique (q := 7) h1 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_86 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^86) = 2^86) : False := by
  have h0 : 6195449970597928748332522715641578258433 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 1109 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 37 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h3 : 19 ∈ P := C.child h2 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 1109) (C.unique (q := 5) h3 h1 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_88 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^88) = 2^88) : False := by
  have h0 : 148481934042154969241780501829489000449 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact C.square (q := 5) h0 (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_99 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^99) = 2^99) : False := by
  have h0 : 329244355096077565991935730125897729 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 227 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 19 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 329244355096077565991935730125897729) (C.unique (q := 5) h2 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_107 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^107) = 2^107) : False := by
  have h0 : 3346902437331832346018436558958369334886401 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 6703 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 419 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (419 : ℕ) ≠ 3346902437331832346018436558958369334886401) (C.unique (q := 7) h2 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_116 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^116) = 2^116) : False := by
  have h0 : 4563438810603420826872624280490561141381005313 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact C.square (q := 29) h0 (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_117 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^117) = 2^117) : False := by
  have h0 : 9304595970494411110326649421962412033 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 971 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply budget_of_list C [9304595970494411110326649421962412033, 971] _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h0
  · exact h1

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_132 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^132) = 2^132) : False := by
  have h0 : 46842071212744845599962218807393559947324348854918184961 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 727 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (727 : ℕ) ≠ 46842071212744845599962218807393559947324348854918184961) (C.unique (q := 7) h1 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_133 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^133) = 2^133) : False := by
  have h0 : 3836232386548105510567872577199319351015739156856833 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 4057 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 2029 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h3 : 29 ∈ P := C.child h2 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (29 : ℕ) ≠ 2029) (C.unique (q := 5) h3 h2 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_147 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^147) = 2^147) : False := by
  have h0 : 2230074519853062314153571827264836150598041600001 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 3469 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 347 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h3 : 29 ∈ P := C.child h2 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (29 : ℕ) ≠ 3469) (C.unique (q := 5) h3 h1 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_205 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^205) = 2^205) : False := by
  have h0 : 47905779865361936656012887182939964920375512098173614759150973091841 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 89 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 317 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h3 : 53 ∈ P := C.child h2 (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply budget_of_list C [5, 23, 137, 89, 53] _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact C.h5
  · exact C.h23
  · exact C.h137
  · exact h1
  · exact h3

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_251 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^251) = 2^251) : False := by
  have h0 : 4661686559697520141696768482149753369468062525063355663959099333948327408328477720621088769 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide : (4661686559697520141696768482149753369468062525063355663959099333948327408328477720621088769 : ℕ) ≠ 2483788281013398950069551842716895472418469388169137840250018522273911908790580543489) (C.unique (q := 5) h0 h1 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_268 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^268) = 2^268) : False := by
  have h0 : 2549752921046269405581793752705868564968158976255933121643003787782311874331836153857 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 379 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 19 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 379) (C.unique (q := 5) h2 h1 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_275 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^275) = 2^275) : False := by
  have h0 : 21706410867284183773918607615892588503368932816149080940707125960217647030740397154369537 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 1237 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 619 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (619 : ℕ) ≠ 21706410867284183773918607615892588503368932816149080940707125960217647030740397154369537) (C.unique (q := 31) h2 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_284 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^284) = 2^284) : False := by
  have h0 : 13925050619474025980350702948110983522812772222325736088332991353008465916350934514925569 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 79 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (79 : ℕ) ≠ 13925050619474025980350702948110983522812772222325736088332991353008465916350934514925569) (C.unique (q := 5) h1 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_286 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^286) = 2^286) : False := by
  have h0 : 39026241630054464719628466792715223313011205973266318488398292576561696100149763734405467204485121 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact C.square (q := 11) h0 (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_287 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^287) = 2^287) : False := by
  have h0 : 42463826197062332927101987706886211984284932304414403241388774176314262479026368645953044383690391553 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 1291 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 5883333886727775976698171995576890538388396263932623497320688846646076849658269832556052481 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide : (1291 : ℕ) ≠ 5883333886727775976698171995576890538388396263932623497320688846646076849658269832556052481) (C.unique (q := 17) h1 h2 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_298 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^298) = 2^298) : False := by
  have h0 : 2012591544618472253233224340148465623118850772941945015628506763962128724166176665709196607489 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 1459 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1459 : ℕ) ≠ 2012591544618472253233224340148465623118850772941945015628506763962128724166176665709196607489) (C.unique (q := 5) h1 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_316 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^316) = 2^316) : False := by
  have h0 : 14951909251446370576765151943186864802218931656496569389629291254755538080464483850160734608556033 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 3361 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact C.square (q := 41) h1 (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_334 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^334) = 2^334) : False := by
  have h0 : 123674225173573992898560847848428356149321021066302878018107598177018659542826127082041293423471601718919169 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 7351 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 919 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (919 : ℕ) ≠ 123674225173573992898560847848428356149321021066302878018107598177018659542826127082041293423471601718919169) (C.unique (q := 5) h2 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_338 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^338) = 2^338) : False := by
  have h0 : 247755967423497752917624201204921579598157719287536606049791179570979479089029742087772746745088985809339547649 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact C.square (q := 5) h0 (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_343 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^343) = 2^343) : False := by
  have h0 : 347206389941000077448971434244226184003078009743951298669883425833762187037434471381900460671035850318352922705921 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply budget_of_list C [5, 23, 137, 347206389941000077448971434244226184003078009743951298669883425833762187037434471381900460671035850318352922705921] _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact C.h5
  · exact C.h23
  · exact C.h137
  · exact h0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_353 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^353) = 2^353) : False := by
  have h0 : 1387735831131908692199243055807000081114674973080411132276928132381881519464873595521804469200103443236187789066241 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 241 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact C.square (q := 11) h1 (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_376 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^376) = 2^376) : False := by
  have h0 : 498911280740480989104565665048026261719748180497263990822582224544981535767711078981306456058903964727927961631076646913 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 461 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (461 : ℕ) ≠ 498911280740480989104565665048026261719748180497263990822582224544981535767711078981306456058903964727927961631076646913) (C.unique (q := 11) h1 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_416 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^416) = 2^416) : False := by
  have h0 : 51498819577471521700929344311825566892098940385849944679155211312011513636532320837313274625876643267210285289922280502344896479233 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 1601 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 89 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply budget_of_list C [5, 23, 51498819577471521700929344311825566892098940385849944679155211312011513636532320837313274625876643267210285289922280502344896479233, 1601, 89] _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact C.h5
  · exact C.h23
  · exact h0
  · exact h1
  · exact h2

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_417 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^417) = 2^417) : False := by
  have h0 : 639483388234682729652752441430977387718779128213782470831766701242328984008727534420659402071397414330001897530822447355859581490167809 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 3847 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 37 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h3 : 19 ∈ P := C.child h2 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 639483388234682729652752441430977387718779128213782470831766701242328984008727534420659402071397414330001897530822447355859581490167809) (C.unique (q := 5) h3 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_425 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^425) = 2^425) : False := by
  have h0 : 15559325025395938443023966129605385671957332328346116710861796244627010890557329458770453474532469216806014151603094000315394547542632293203969 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 109 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (109 : ℕ) ≠ 15559325025395938443023966129605385671957332328346116710861796244627010890557329458770453474532469216806014151603094000315394547542632293203969) (C.unique (q := 5) h1 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_452 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^452) = 2^452) : False := by
  have h0 : 2511954631165617413738463080060943670726184542535371216332830128368289379719903223015316271266766882577995274671255910938295583228492251137 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 1579 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 79 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (79 : ℕ) ≠ 1579) (C.unique (q := 5) h2 h1 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_517 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^517) = 2^517) : False := by
  have h0 : 291675363813893396835829399522430668258063953021096166863226950723300150980461320189252680402113872473383784533266925139951127792754319645771850195857716328129749843969 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 29 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (29 : ℕ) ≠ 291675363813893396835829399522430668258063953021096166863226950723300150980461320189252680402113872473383784533266925139951127792754319645771850195857716328129749843969) (C.unique (q := 5) h1 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_544 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^544) = 2^544) : False := by
  have h0 : 103654973826275244659954807217085022028357821605676159226641408392976737858671080532150697407833645348734177780996321423638718449918588664834756189767133375222303948801 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 5449 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact C.square (q := 5) h1 (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_547 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^547) = 2^547) : False := by
  have h0 : 285173721235758208215229266419071564426248645773596592799282924701275059388102833718621316029366896929742381303472084010556199733310244804228228611399519259540487560757249 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact C.square (q := 5) h0 (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_569 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^569) = 2^569) : False := by
  have h0 : 818241976915914640716790324120916391741122998161921580405715222043674442752043550974946992483230258506931963939895456073705550314552797426695434976107721739557639585629450386014208001 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact C.square (q := 7) h0 (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_600 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^600) = 2^600) : False := by
  have h0 : 825014840099307234040894887379208911733247107969976047010011452154810417311069831296885590518351080011909699691156757619335517806682584983141491918731152258368765397779747077000066555199881217 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 149 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact C.square (q := 5) h1 (by norm_num) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_635 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^635) = 2^635) : False := by
  have h0 : 621802840934398699842981068930362273491277998546334864786503640662084385675623859420914113255412708059450951839534001128117429406257242929611523880153894273960553344838790619418848302221447945705750529 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 331 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 83 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h3 : 13 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (83 : ℕ) ≠ 13) (C.unique (q := 7) h2 h3 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_637 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^637) = 2^637) : False := by
  have h0 : 436862814018560436575329463589014294941176416026064110472818841973891395810565277112714163509260946271604558426290811688813064854481140939208688826686041452953504994059344089500335369655996804759553 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 6067 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 41 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (41 : ℕ) ≠ 436862814018560436575329463589014294941176416026064110472818841973891395810565277112714163509260946271604558426290811688813064854481140939208688826686041452953504994059344089500335369655996804759553) (C.unique (q := 7) h2 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_642 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^642) = 2^642) : False := by
  have h0 : 3864859579977785481793229582371514537547178690946256748101548509937219285979461863992397427374646130977757517718998474662708652364737028311868591225347114176617634347703748977112066221295241842640551937 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 839 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (839 : ℕ) ≠ 3864859579977785481793229582371514537547178690946256748101548509937219285979461863992397427374646130977757517718998474662708652364737028311868591225347114176617634347703748977112066221295241842640551937) (C.unique (q := 7) h1 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_692 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^692) = 2^692) : False := by
  have h0 : 117859920044068243896618429563282882912487301207006739289383356484383779832218967170484340828469716235304587145933743190632341653855680855308207599704918705294309230381221711778231966075095605883859914421704851457 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 3929 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 131 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (131 : ℕ) ≠ 117859920044068243896618429563282882912487301207006739289383356484383779832218967170484340828469716235304587145933743190632341653855680855308207599704918705294309230381221711778231966075095605883859914421704851457) (C.unique (q := 11) h2 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_723 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^723) = 2^723) : False := by
  have h0 : 3133610609001399381139639644575521216010562841207865968714443284543170954983696691450554878953937061538817398492860871122982953901284638947214852103577770008078804266991966288871009726600078615468112878798499159929730430402561 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 4721 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 787 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h3 : 197 ∈ P := C.child h2 (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply budget_of_list C [5, 23, 137, 3133610609001399381139639644575521216010562841207865968714443284543170954983696691450554878953937061538817398492860871122982953901284638947214852103577770008078804266991966288871009726600078615468112878798499159929730430402561, 4721, 197] _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact C.h5
  · exact C.h23
  · exact C.h137
  · exact h0
  · exact h1
  · exact h3

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_744 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^744) = 2^744) : False := by
  have h0 : 12585071358257318447843862201625129432376414437763138956720297167989190194925502332508532023471350729540963850904096719982584410071350023581768457258081474002111308380295967290093665054195963650717483037134733185179318617112577 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 11 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 211 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h3 : 53 ∈ P := C.child h2 (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply budget_of_list C [5, 23, 137, 12585071358257318447843862201625129432376414437763138956720297167989190194925502332508532023471350729540963850904096719982584410071350023581768457258081474002111308380295967290093665054195963650717483037134733185179318617112577, 11, 53] _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact C.h5
  · exact C.h23
  · exact C.h137
  · exact h0
  · exact h1
  · exact h3

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_851 {m : ℕ} {P : Finset ℕ} (C : Support m P)
    (hm : m % (2 * 2^851) = 2^851) : False := by
  have h0 : 1912433845940240030780303390415061030638234143917198358582728684434187696118532593094032867077053876349420508016120675083460906634186762952840930000046826830940019392268070067304893460248932559942129589202924549884513345492603382906861999417309288584396684161712129 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 41 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (41 : ℕ) ≠ 1912433845940240030780303390415061030638234143917198358582728684434187696118532593094032867077053876349420508016120675083460906634186762952840930000046826830940019392268070067304893460248932559942129589202924549884513345492603382906861999417309288584396684161712129) (C.unique (q := 7) h1 h0 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 15000 in
theorem excludes_fifty_of_support {m : ℕ} {P : Finset ℕ} (C : Support m P) {t : ℕ}
    (ht : t ∈ ([21, 23, 30, 38, 39, 52, 55, 58, 65, 73, 81, 86, 88, 99, 107, 116, 117, 132, 133, 147, 205, 251, 268, 275, 284, 286, 287, 298, 316, 334, 338, 343, 353, 376, 416, 417, 425, 452, 517, 544, 547, 569, 600, 635, 637, 642, 692, 723, 744, 851] : List ℕ)) :
    m % (2 * 2^t) ≠ 2^t := by
  intro hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact level_21 C hm
  · exact level_23 C hm
  · exact level_30 C hm
  · exact level_38 C hm
  · exact level_39 C hm
  · exact level_52 C hm
  · exact level_55 C hm
  · exact level_58 C hm
  · exact level_65 C hm
  · exact level_73 C hm
  · exact level_81 C hm
  · exact level_86 C hm
  · exact level_88 C hm
  · exact level_99 C hm
  · exact level_107 C hm
  · exact level_116 C hm
  · exact level_117 C hm
  · exact level_132 C hm
  · exact level_133 C hm
  · exact level_147 C hm
  · exact level_205 C hm
  · exact level_251 C hm
  · exact level_268 C hm
  · exact level_275 C hm
  · exact level_284 C hm
  · exact level_286 C hm
  · exact level_287 C hm
  · exact level_298 C hm
  · exact level_316 C hm
  · exact level_334 C hm
  · exact level_338 C hm
  · exact level_343 C hm
  · exact level_353 C hm
  · exact level_376 C hm
  · exact level_416 C hm
  · exact level_417 C hm
  · exact level_425 C hm
  · exact level_452 C hm
  · exact level_517 C hm
  · exact level_544 C hm
  · exact level_547 C hm
  · exact level_569 C hm
  · exact level_600 C hm
  · exact level_635 C hm
  · exact level_637 C hm
  · exact level_642 C hm
  · exact level_692 C hm
  · exact level_723 C hm
  · exact level_744 C hm
  · exact level_851 C hm

/-- Excludes the listed valuations for an actual unitary perfect number. -/
theorem excludes_fifty {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hcore : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (hseven : n.factorization 3 = 7) (hm : 10 ≤ padicValNat 2 n)
    (ht : t ∈ ([21, 23, 30, 38, 39, 52, 55, 58, 65, 73, 81, 86, 88, 99, 107, 116, 117, 132, 133, 147, 205, 251, 268, 275, 284, 286, 287, 298, 316, 334, 338, 343, 353, 376, 416, 417, 425, 452, 517, 544, 547, 569, 600, 635, 637, 642, 692, 723, 744, 851] : List ℕ)) :
    padicValNat 2 n % (2 * 2^t) ≠ 2^t := by
  obtain ⟨P,C⟩ := support hn hcore hseven hm
  exact excludes_fifty_of_support C ht

end SevenLevelExclusion
