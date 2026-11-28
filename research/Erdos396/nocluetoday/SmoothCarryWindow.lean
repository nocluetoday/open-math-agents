import SmoothPowerWindow
import RelativePowerFinal

/-! Smooth windows with central-binomial divisibility failures confined to a power band. -/

namespace OMA.SmoothParameters

open Finset OMA.RelativePower
open scoped Classical

theorem sq_le_binary_power (s : ℕ) (hs : 4 ≤ s) : s^2 ≤ 2^s := by
  induction s,hs using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have hspace := Nat.mul_le_mul_left n hn
    nlinarith only [hspace,ih,hn]

/-- Infinitely many parameter values pass every valuation comparison at primes
p with p^(2s+1) ≤ t, for a fixed s depending on the family and width. -/
theorem good_power_parameters {A D c w : ℕ} (hA : 0 < A) (hD : 0 < D) (hw : w ≤ c) :
    ∃ s : ℕ, 0 < s ∧ ∀ L, ∃ t ≥ L, ∀ p : ℕ, p.Prime → p^(2*s+1) ≤ t →
      ((A*t^D+c).descFactorial w).factorization p ≤ (A*t^D+c).centralBinom.factorization p := by
  classical
  let B := 32*D*w
  let s := 4*B+8
  have hs : 4 ≤ s := by dsimp [s]; omega
  have hgap : 2*(B*(s+2)+1) ≤ 2^s := by
    apply le_trans _ (sq_le_binary_power s hs)
    dsimp [s]
    ring_nf
    omega
  obtain ⟨M,hM⟩ := relative_power_cutoff A D c w s 1 hA hD hw (by omega)
  refine ⟨s,by omega,?_⟩
  intro L
  let N := M+2*L+2
  have hN : M ≤ N := by dsimp [N]; omega
  let bad := (range N).filter fun t => ∃ p : ℕ, p.Prime ∧ p^(2*s+1) ≤ N ∧
      (A*t^D+c).centralBinom.factorization p < ((A*t^D+c).descFactorial w).factorization p
  have bound := hM N hN
  change 1*2^s*bad.card ≤ 1*(B*N*(s+2))+N at bound
  simp only [one_mul] at bound
  have hh : 2*bad.card ≤ N := by
    apply Nat.le_of_mul_le_mul_left (c:=2^s) _ (by positivity)
    calc
      _ = 2*(2^s*bad.card) := by ring
      _ ≤ 2*(B*N*(s+2)+N) := Nat.mul_le_mul_left _ bound
      _ = (2*(B*(s+2)+1))*N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hgap
  by_contra! hall
  have hsub : Ico L N ⊆ bad := by
    intro t ht
    obtain ⟨htL,htN⟩ := mem_Ico.mp ht
    obtain ⟨p,hp,hpt,hfail⟩ := hall t htL
    exact mem_filter.mpr ⟨mem_range.mpr htN,p,hp,hpt.trans htN.le,hfail⟩
  have hc := card_le_card hsub
  rw [Nat.card_Ico] at hc
  dsimp only [N] at hc hh
  omega

/-- For every width and every prescribed smoothness exponent, there are
arbitrarily large endpoints n at which only primes in one intermediate
power range can obstruct the original divisibility. E is fixed before n. -/
theorem smooth_carry_window (w k : ℕ) : ∃ E : ℕ, 0 < E ∧ ∀ L : ℕ, ∃ n ≥ L, w ≤ n ∧
    (∀ i < w, ∀ p : ℕ, p.Prime → p ∣ n-i → p^k ≤ n) ∧
    (∀ p : ℕ, p.Prime → p^E ≤ n →
      (n.descFactorial w).factorization p ≤ n.centralBinom.factorization p) := by
  obtain ⟨A,D,T,hA,hD,hsmooth⟩ := smooth_power_window w k
  obtain ⟨s,hs,hgood⟩ := good_power_parameters (w:=w) (c:=w) hA hD le_rfl
  refine ⟨(2*s+1)*(D+1),by positivity,?_⟩
  intro L
  obtain ⟨t,ht,hpGood⟩ := hgood (L+T+A+w+1)
  let n := A*t^D+w
  have ht1 : 0 < t := by omega
  have hpow : 1 ≤ t^D := pow_pos ht1 _
  have htD : t ≤ t^D := Nat.le_self_pow hD.ne' t
  have htn : t ≤ n := by
    have hmul := Nat.mul_le_mul_right (t^D) (show 1 ≤ A by omega)
    dsimp only [n]
    rw [one_mul] at hmul
    omega
  have hnmax : n ≤ t^(D+1) := by
    rw [pow_succ]
    have hww := Nat.mul_le_mul_left w hpow
    rw [mul_one] at hww
    dsimp only [n]
    calc
      _ ≤ A*t^D+w*t^D := Nat.add_le_add_left hww _
      _ = t^D*(A+w) := by ring
      _ ≤ t^D*t := Nat.mul_le_mul_left _ (by omega)
  refine ⟨n,by omega,by dsimp [n]; omega,hsmooth t (by omega),?_⟩
  intro p hp hcut
  apply hpGood p hp
  rw [pow_mul] at hcut
  exact (Nat.pow_le_pow_iff_left (by omega : D+1 ≠ 0)).mp (hcut.trans hnmax)

end OMA.SmoothParameters

#print axioms OMA.SmoothParameters.smooth_carry_window
