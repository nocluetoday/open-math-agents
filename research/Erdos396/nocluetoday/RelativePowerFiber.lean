import Mathlib

/-! Fibers of a power map on prime-power residues meeting a fixed window. -/

namespace OMA.RelativePower

open Finset

theorem power_fiber {p j A D c y : ℕ} (hp : p.Prime) (hpodd : p ≠ 2) (hj : 0<j)
    (hd : 0<D) (hA : ¬p ∣ A) (hc : c<p) (hy : y%p<c) :
    ((range (p^j)).filter (fun t => (A*t^D+c)%(p^j)=y)).card ≤ D := by
  classical
  let M := p^j
  have hM : 0<M := pow_pos hp.pos _
  let : NeZero M := ⟨hM.ne'⟩
  let : IsCyclic (ZMod M)ˣ := ZMod.isCyclic_units_of_prime_pow p hp hpodd j
  let S := (range M).filter (fun t => (A*t^D+c)%M=y)
  change S.card ≤ D
  by_cases hne : S.Nonempty
  · obtain ⟨b,hb⟩ := hne
    have hcop {t : ℕ} (ht : t ∈ S) : t.Coprime M := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro hpt
      have hpd : p∣A*t^D := dvd_mul_of_dvd_right (hpt.trans (dvd_pow_self t hd.ne')) _
      have he := congrArg (fun a : ℕ => a%p) (mem_filter.mp ht).2
      change ((A*t^D+c)%M)%p=y%p at he
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p hj.ne'),Nat.add_mod,
        Nat.mod_eq_zero_of_dvd hpd,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hc] at he
      omega
    let U : ℕ → (ZMod M)ˣ := fun t =>
      if h : t.Coprime M then ZMod.unitOfCoprime t h else 1
    have hU {t : ℕ} (ht : t∈S) : (U t : ZMod M) = (t : ZMod M) := by
      dsimp only [U]
      rw [dif_pos (hcop ht),ZMod.coe_unitOfCoprime]
    let f : ℕ → (ZMod M)ˣ := fun t => U t / U b
    have hin : ∀ t ∈ S, f t ^ D = 1 := by
      intro t ht
      have heq : A*t^D+c ≡ A*b^D+c [MOD M] :=
        (mem_filter.mp ht).2.trans (mem_filter.mp hb).2.symm
      have hg : (A*t^D : ℕ) ≡ A*b^D [MOD M] := Nat.ModEq.add_right_cancel' c heq
      have hunit : A.Coprime M := (hp.coprime_iff_not_dvd.mpr hA).symm.pow_right _
      have hh := Nat.ModEq.cancel_left_of_coprime hunit.symm hg
      have hz : (t : ZMod M)^D=(b : ZMod M)^D := by
        simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr hh
      have hu : U t^D=U b^D := Units.ext (by simp only [Units.val_pow_eq_pow_val, hU ht,hU hb,hz])
      dsimp [f]
      rw [div_pow,hu]
      simp
    apply (card_le_card_of_injOn f (t:=(univ.filter (fun u : (ZMod M)ˣ => u^D=1))) ?_ ?_).trans
      (IsCyclic.card_pow_eq_one_le hd)
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _,hin t ht⟩
    · intro t ht s hs he
      have hv : U t = U s := div_left_injective he
      have hz := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) hv
      change (U t : ZMod M) = (U s : ZMod M) at hz
      rw [hU ht,hU hs] at hz
      have hmod := (ZMod.natCast_eq_natCast_iff ..).mp hz
      exact hmod.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp ht).1) (mem_range.mp (mem_filter.mp hs).1)
  · have h := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [h]

theorem power_preimage {p j A D c w : ℕ} (hp : p.Prime) (hpodd : p≠2)
    (hj : 0<j) (hd : 0<D) (hA : ¬p∣A) (hw : w≤c) (hc : c<p) (R : Finset ℕ)
    (hR : ∀ y ∈ R, y%p<w) :
    ((range (p^j)).filter (fun t => (A*t^D+c)%(p^j) ∈ R)).card ≤ D*R.card := by
  classical
  apply card_le_mul_card_image_of_maps_to (f:=fun t => (A*t^D+c)%(p^j))
    (fun _ ht => (mem_filter.mp ht).2) D
  intro y hy
  apply le_trans _ (power_fiber hp hpodd hj hd hA hc ((hR y hy).trans_le hw))
  apply card_le_card
  intro t ht
  obtain ⟨hm,he⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨(mem_filter.mp hm).1,he⟩

end OMA.RelativePower

#print axioms OMA.RelativePower.power_preimage
