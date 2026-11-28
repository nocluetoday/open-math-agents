import CubicCarry
import RelativePowerFiber
import ModeratePrimeDensity
import PolynomialPrimeDensity

/-!
Power-cutoff estimates for the parameters of A*t^D+c. The ambient prime-band
estimate is from RGerhardt-Pressmind et al., ModeratePrimeDensity.lean at
da3c069abd6f9c32453eaf6bd960a8ee7b58a21c. The fixed-prime estimate is from
CataP97's PolynomialPrimeDensity.lean at 049f4e6a6f06172c85053394b839ca6e607f49b2.
-/

namespace OMA.RelativePower

open Finset Erdos396ModeratePrimeTails
open scoped Classical

theorem periodic_count (S : Finset ℕ) (N M : ℕ) :
    ((range N).filter (fun t => t%M∈S)).card ≤ (N/M+1)*S.card := by
  rw [← card_range (n:=N/M+1),← card_product]
  apply card_le_card_of_injOn (fun t : ℕ => (t/M,t%M))
  · intro t ht
    obtain ⟨htN,hS⟩ := mem_filter.mp ht
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp htN).le)),hS⟩
  · intro x _ y _ h
    obtain ⟨hq,hr⟩ := Prod.mk.inj h
    rw [← Nat.div_add_mod x M, ← Nat.div_add_mod y M,hq,hr]

theorem residue_window {p n w : ℕ} (hp : p.Prime) (hw : w ≤ n) (hwsmall : w≤p)
    (hn : 0<(n.descFactorial w).factorization p) : n%p<w := by
  obtain ⟨i,hi,hD⟩ := Erdos396SquareCover.divisor_offset hp w
    (Nat.dvd_of_factorization_pos hn.ne')
  have hm := Nat.modEq_of_dvd' (show i≤n by omega) hD
  change i%p = n%p at hm
  rwa [← hm,Nat.mod_eq_of_lt (by omega : i<p)]

theorem supply_zero_of_remainder {n p j : ℕ} (hp : p.Prime) (h : n.centralBinom.factorization p=0) :
    (n%p^j).centralBinom.factorization p=0 := by
  have no_carry (k : ℕ) : 2*(n%p^k)<p^k := by
    by_contra! hk
    have hkpos : 0<k := by by_contra! h0; simp [show k=0 by omega,Nat.mod_one] at hk
    let b := Nat.log p (n+n)+k+1
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
      Nat.factorization_choose' hp (by dsimp [b]; omega : Nat.log p (n+n)<b)] at h
    have hmem : k ∈ (Ico 1 b).filter (fun i => p^i≤n%p^i+n%p^i) :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hkpos, by dsimp [b]; omega⟩,by omega⟩
    have hpos := card_pos.mpr (show ((Ico 1 b).filter (fun i => p^i≤n%p^i+n%p^i)).Nonempty from ⟨_,hmem⟩)
    omega
  let u := n%p^j
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp
    (by omega : Nat.log p (u+u)<Nat.log p (u+u)+1)]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro k hk
  have hb := (mem_filter.mp hk).2
  by_cases hkj : k≤j
  · rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hkj)] at hb
    have := no_carry k
    omega
  · have hkpow := Nat.pow_le_pow_right hp.pos (by omega : j≤k)
    have hu := Nat.mod_lt n (pow_pos hp.pos j)
    rw [Nat.mod_eq_of_lt (by omega : n%p^j < p^k)] at hb
    have := no_carry j
    omega

theorem truncated_single {p n w j : ℕ} (hp : p.Prime) (hj : 2≤j) (hw : w≤n)
    (hwp : w≤p) (hd : (n.descFactorial w).factorization p=1)
    (hs : n.centralBinom.factorization p=0) : n%p^j∈singleCopyFailures (p^j) w p := by
  let i := n%p
  let u := n%p^j
  have hi : i<w := residue_window hp hw hwp (by omega)
  have hmod : i ≡ n [MOD p] := Nat.mod_modEq n p
  have hd1 : p∣n-i := (Nat.modEq_iff_dvd' (by omega : i≤n)).mp hmod
  have he : (n-i).factorization p=1 := (OMA.CubicCarry.local_demand hw hi hwp hd1) ▸ hd
  have hnd : ¬p^2∣n-i := by
    intro h
    have := (hp.pow_dvd_iff_le_factorization (by omega : n-i ≠ 0)).mp h
    omega
  have huv : u%p=i := Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))
  have usq : u ≡ n [MOD p^2] := (Nat.mod_modEq n (p^j)).of_dvd (pow_dvd_pow p hj)
  have huw : w≤u := by
    by_contra! h
    have hh : u=i := by rwa [Nat.mod_eq_of_lt (by omega : u<p)] at huv
    apply hnd
    exact (Nat.modEq_iff_dvd' (by omega : i≤n)).mp (hh ▸ usq)
  have hdu : p∣u-i := (Nat.modEq_iff_dvd' (by omega : i≤u)).mp (by
    change i%p=u%p; rw [huv,Nat.mod_eq_of_lt (by omega : i<p)])
  have hnu : ¬p^2∣u-i := by
    intro h
    apply hnd
    exact (Nat.modEq_iff_dvd' (by omega : i≤n)).mp
      (((Nat.modEq_iff_dvd' (by omega : i≤u)).mpr h).trans usq)
  have hu0 : u-i≠0 := by omega
  have e1 := (hp.pow_dvd_iff_le_factorization hu0 (k:=1)).mp (by simpa using hdu)
  have e2 := mt (hp.pow_dvd_iff_le_factorization hu0 (k:=2)).mpr hnu
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)),huw,?_,supply_zero_of_remainder hp hs⟩
  change (u.descFactorial w).factorization p=1
  rw [OMA.CubicCarry.local_demand huw hi hwp hdu]
  omega

noncomputable def relativeSingle (A D c N w p : ℕ) : Finset ℕ :=
  (range N).filter fun t => let n := A*t^D+c
    w≤n ∧ (n.descFactorial w).factorization p=1 ∧ n.centralBinom.factorization p=0

theorem relative_single_geometric {A D c N w p r : ℕ} (hp : p.Prime) (hp3 : 3≤p)
    (hd : 0<D) (hA : ¬p∣A) (hwc : w≤c) (hcp : c<p) (hr : 1≤r)
    (hN : p^(2*r+1)≤N) :
    (relativeSingle A D c N w p).card*p*2^r ≤ 4*N*D*w := by
  let M := p^(2*r+1)
  let R := singleCopyFailures M w p
  let S := (range M).filter (fun u => (A*u^D+c)%M∈R)
  have hM : 0<M := pow_pos hp.pos _
  have hR : ∀ y∈R, y%p<w := by
    intro y hy
    obtain ⟨_,hwy,he,_⟩ := mem_filter.mp hy
    exact residue_window hp hwy (by omega) (by omega)
  have hS : S.card≤D*R.card :=
    power_preimage hp (by omega) (by omega) hd hA hwc hcp R hR
  have hsub : relativeSingle A D c N w p ⊆ (range N).filter (fun t => t%M ∈ S) := by
    intro t ht
    obtain ⟨hNt,hw,h1,h0⟩ := mem_filter.mp ht
    apply mem_filter.mpr
    refine ⟨hNt,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hM),?_⟩⟩
    have he := (((Nat.mod_modEq t M).pow D).mul_left A).add_right c
    change (A*(t%M)^D+c)%M = (A*t^D+c)%M at he
    rw [he]
    exact truncated_single hp (by omega : 2≤2*r+1) hw (by omega) h1 h0
  have hcard := (card_le_card hsub).trans (periodic_count S N M)
  have hbase := single_copy_geometric (N:=M) hp hp3 (by omega : w≤p) (le_rfl : p^(2*r+1)≤M)
  have hmult : (N/M+1)*M≤2*N := by
    have := Nat.div_mul_le_self N M
    change M≤N at hN
    rw [add_mul,one_mul]
    omega
  calc
    _ ≤ ((N/M+1)*(D*R.card))*p*2^r := by gcongr; exact hcard.trans (Nat.mul_le_mul_left _ hS)
    _ = ((N/M+1)*D)*(R.card*p*2^r) := by ring
    _ ≤ ((N/M+1)*D)*(2*M*w) := Nat.mul_le_mul_left _ hbase
    _ = ((N/M+1)*M)*(2*D*w) := by ring
    _ ≤ (2*N)*(2*D*w) := Nat.mul_le_mul_right _ hmult
    _ = _ := by ring

noncomputable def parameterTail (A D c N w T d : ℕ) : Finset ℕ :=
  (range N).filter fun t => let n := A*t^D+c
    w≤n ∧ ∃ p, p.Prime ∧ T<p ∧ p^d≤N ∧
      (n.descFactorial w).factorization p=1 ∧ n.centralBinom.factorization p=0

/- The geometric summation and partition into prime bands below adapt the
   ambient argument in ExponentialTail.single_tail (desk note 214427) to
   parameter counts. The uniform fiber bound contributes the factor D. -/
private theorem block_sum (C : ℕ) (f : ℕ → ℕ)
    (hf : ∀ r, 1≤r → 2^r*f r ≤ C*(r+1)) (s k : ℕ) (hs : 1 ≤ s) :
    2^s * (∑ i ∈ range k, f (s+i)) ≤ 2*C*(s+2) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ',Nat.add_zero,Nat.mul_add]
    have ht := ih (s+1) (by omega)
    have hshift : (∑ i ∈ range k, f (s+(i+1))) = ∑ i ∈ range k, f ((s+1)+i) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      omega
    rw [hshift]
    rw [pow_succ] at ht
    have head := hf s hs
    nlinarith only [ht,head]

theorem parameter_single_tail {A D c N w T s : ℕ} (hN : 0<N) (hT : 2≤T)
    (hs : 1 ≤ s) (hA : 0<A) (hAT : A≤T) (hD : 0<D) (hwc : w≤c) (hcT : c≤T) :
    2^s*(parameterTail A D c N w T (2*s+1)).card ≤ 32*D*w*N*(s+2) := by
  classical
  let band (r : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ T < p ∧
    p^(2*r+1) ≤ N ∧ N < p^(2*r+3)
  let f (r : ℕ) := ∑ p ∈ band r, (relativeSingle A D c N w p).card
  have point (r : ℕ) (hr : 1≤r) (p : ℕ) (hp : p ∈ band r) :
      2^r*(relativeSingle A D c N w p).card ≤ 8*D*w*(N/p) := by
    obtain ⟨pn,pr,pt,pl,_⟩ := mem_filter.mp hp
    have hne := pr.pos
    have hi : p ≤ N := by simpa [Nat.lt_succ_iff] using mem_range.mp pn
    have hq : 1 ≤ N/p := (Nat.le_div_iff_mul_le hne).mpr (by simpa using hi)
    have hu : N ≤ 2*(N/p)*p := by
      have split := Nat.div_add_mod N p
      have small := Nat.mod_lt N hne
      have grow := Nat.mul_le_mul_left p hq
      nlinarith only [split,small,grow]
    have g := relative_single_geometric (r:=r) pr (by omega) hD (by
      intro hh; have := Nat.le_of_dvd hA hh; omega) hwc (by omega) hr pl
    apply Nat.le_of_mul_le_mul_left (c:=p) _ hne
    calc
      _ = (relativeSingle A D c N w p).card*p*2^r := by ring
      _ ≤ 4*N*D*w := g
      _ ≤ 4*(2*(N/p)*p)*D*w := by gcongr
      _ = _ := by ring
  have per (r : ℕ) (hr : 1≤r) : 2^r*f r ≤ (16*D*w*N)*(r+1) := by
    have cnt : ∑ p ∈ band r, N/p ≤ (2*r+2)*N := by
      apply BandCount.band_count
      · exact fun p hp => (mem_filter.mp hp).2.1
      · exact fun p hp => (mem_filter.mp hp).2.2.2.2
    calc
      _ = ∑ p ∈ band r, 2^r*(relativeSingle A D c N w p).card := by simp only [f,Finset.mul_sum]
      _ ≤ ∑ p ∈ band r, 8*D*w*(N/p) := sum_le_sum (point r hr)
      _ = 8*D*w*(∑ p ∈ band r, N/p) := (Finset.mul_sum ..).symm
      _ ≤ 8*D*w*((2*r+2)*N) := Nat.mul_le_mul_left _ cnt
      _ = _ := by ring
  let U (i : ℕ) := (band (s+i)).biUnion (relativeSingle A D c N w)
  have sub : parameterTail A D c N w T (2*s+1) ⊆ (range (N+1)).biUnion U := by
    intro n hn
    obtain ⟨nN,wn,p,pr,pt,pc,p1,p0⟩ := mem_filter.mp hn
    have le := (Nat.le_log_iff_pow_le pr.one_lt hN.ne').mpr pc
    let m := Nat.log p N
    let r := (m-1)/2
    have lo : 2*r+1 ≤ m := by dsimp [r,m]; omega
    have hi : m+1 ≤ 2*r+3 := by dsimp [r,m]; omega
    have sr : s ≤ r := by dsimp [r,m]; omega
    have rN : r ≤ N := by have := Nat.log_le_self p N; dsimp [r,m]; omega
    let i := r-s
    have eq : s+i = r := by dsimp [i]; omega
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by dsimp [i]; omega),?_⟩
    change n ∈ (band (s+i)).biUnion (relativeSingle A D c N w)
    rw [eq]
    have pm : p ≤ N := le_trans (by simpa using Nat.pow_le_pow_right pr.pos (by omega : 1 ≤ 2*s+1)) pc
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),pr,pt,?_,?_⟩,
      mem_filter.mpr ⟨nN,wn,p1,p0⟩⟩
    · exact (Nat.pow_le_pow_right pr.pos lo).trans (Nat.pow_log_le_self _ hN.ne')
    · exact (Nat.lt_pow_succ_log_self pr.one_lt N).trans_le (Nat.pow_le_pow_right pr.pos hi)
  have card : (parameterTail A D c N w T (2*s+1)).card ≤ ∑ i ∈ range (N+1), f (s+i) :=
    (card_le_card sub).trans ((card_biUnion_le).trans (sum_le_sum fun i _ => card_biUnion_le))
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ card
    _ ≤ _ := block_sum (16*D*w*N) f per s (N+1) hs
    _ = _ := by ring

noncomputable def squareParameters (A D c N w p : ℕ) : Finset ℕ :=
  (range N).filter fun t => (A*t^D+c)%p^2 < w

theorem square_parameters_bound {A D c N w p : ℕ} (hp : p.Prime) (hp3 : 3≤p)
    (hd : 0<D) (hA : ¬p∣A) (hw : w≤c) (hc : c<p) (hN : p^2≤N) :
    (squareParameters A D c N w p).card ≤ 2*D*w*(N/p^2) := by
  let S := (range (p^2)).filter (fun t => (A*t^D+c)%(p^2) ∈ range w)
  have hS : S.card ≤ D*w := by
    have hh := power_preimage (j:=2) hp (by omega) (by decide) hd hA hw hc (range w) (by
      intro y hy
      have hyw := mem_range.mp hy
      rwa [Nat.mod_eq_of_lt (by omega : y<p)])
    simpa [S] using hh
  have hsub : squareParameters A D c N w p ⊆ (range N).filter (fun t => t%p^2 ∈ S) := by
    intro t ht
    obtain ⟨htN,hv⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨htN,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)),?_⟩⟩
    apply mem_range.mpr
    have he := (((Nat.mod_modEq t (p^2)).pow D).mul_left A).add_right c
    exact he ▸ hv
  have h := (card_le_card hsub).trans (periodic_count S N (p^2))
  have hquot : 1≤N/p^2 := (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by simpa using hN)
  calc
    _ ≤ (N/p^2+1)*(D*w) := h.trans (Nat.mul_le_mul_left _ hS)
    _ ≤ (2*(N/p^2))*(D*w) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem square_parameter_cover {A D c w N T : ℕ} (hT : 2≤T) (hA : 0<A) (hAT : A≤T)
    (hd : 0<D) (hw : w≤c) (hcT : c≤T) :
    ∃ E : Finset ℕ, E.card ≤ 2*D*w*(N/T) ∧
      ∀ t<N, ∀ p, p.Prime → T<p → p^2≤N → (A*t^D+c)%p^2<w → t∈E := by
  classical
  let block (j : ℕ) := if (T+j+1).Prime ∧ (T+j+1)^2≤N
    then squareParameters A D c N w (T+j+1) else ∅
  let E := (range N).biUnion block
  refine ⟨E,?_,?_⟩
  · have bound (j : ℕ) : (block j).card ≤ (2*D*w)*(N/(T+j+1)^2) := by
      dsimp only [block]
      split_ifs with h
      · exact square_parameters_bound h.1 (by omega) hd (by
          intro hh; have := Nat.le_of_dvd hA hh; omega) hw (by omega) h.2
      · simp
    calc
      _ ≤ ∑ j ∈ range N, (block j).card := card_biUnion_le
      _ ≤ ∑ j ∈ range N, (2*D*w)*(N/(T+j+1)^2) := sum_le_sum (fun j _ => bound j)
      _ = (2*D*w)*(∑ j ∈ range N, N/(T+j+1)^2) := (Finset.mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans
        (Erdos396SquareCover.square_telescope N T N (by omega)))
  · intro t ht p hp htp hps hres
    have hpN : p≤N := (by nlinarith only [hp.two_le,hps] : p≤N)
    have hidx : T+(p-T-1)+1=p := by omega
    apply mem_biUnion.mpr
    refine ⟨p-T-1,mem_range.mpr (by omega),?_⟩
    dsimp only [block]
    rw [hidx,if_pos ⟨hp,hps⟩]
    exact mem_filter.mpr ⟨mem_range.mpr ht,hres⟩

/-- For fixed width w and F(t)=A*t^D+c with w≤c, the failure proportion
for primes p with p^(2s+1)≤N has upper limit at most 32*D*w*(s+2)/2^s
among t<N. K controls the additive error. -/
theorem relative_power_cutoff (A D c w s K : ℕ) (hA : 0<A) (hD : 0<D)
    (hw : w≤c) (hs : 1 ≤ s) :
    ∃ M : ℕ, ∀ N≥M,
      K*2^s*((range N).filter fun t => let n := A*t^D+c
        ∃ p, p.Prime ∧ p^(2*s+1)≤N ∧ n.centralBinom.factorization p <
          (n.descFactorial w).factorization p).card
      ≤ K*(32*D*w*N*(s+2))+N := by
  classical
  let C := 2*(K*2^s)
  let T := 2+A+c+C*(2*D*w)
  have hT : 2≤T := by dsimp [T]; omega
  have haT : A≤T := by dsimp [T]; omega
  have hcT : c≤T := by dsimp [T]; omega
  have hCT : C*(2*D*w)≤T := by dsimp [T]; omega
  let P := (range (T+1)).filter Nat.Prime
  let F : Polynomial ℕ := Polynomial.C A * Polynomial.X^D + Polynomial.C c
  have hdeg : 0<F.natDegree := by
    dsimp only [F]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp [hA.ne']
      exact hD
    · simpa [hA.ne'] using hD
  have hF (t : ℕ) : F.eval t=A*t^D+c := by simp [F]
  obtain ⟨M,hMf⟩ := Erdos396PolynomialPrimeDensity.polynomial_finite_prime_failures_density_zero
    P (fun p hp => (mem_filter.mp hp).2) F hdeg w C
  refine ⟨M+1,?_⟩
  intro N hN
  have hNpos : 0<N := by omega
  let G (t : ℕ) := A*t^D+c
  let small := (range N).filter fun t => ∃ p ∈ P,
    (G t).centralBinom.factorization p < ((G t).descFactorial w).factorization p
  have hsmall : C*small.card≤N := by
    have hh := hMf N (by omega)
    simpa only [hF,G,small] using hh
  obtain ⟨E,hsize,hcover⟩ := square_parameter_cover (N:=N) hT hA haT hD hw hcT
  have hE : C*E.card≤N := calc
    _ ≤ C*((2*D*w)*(N/T)) := Nat.mul_le_mul_left C hsize
    _ = (C*(2*D*w))*(N/T) := (mul_assoc ..).symm
    _ ≤ T*(N/T) := Nat.mul_le_mul_right _ hCT
    _ ≤ N := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  let large := parameterTail A D c N w T (2*s+1)
  let failures := (range N).filter fun t => ∃ p : ℕ, p.Prime ∧ p^(2*s+1)≤N ∧
      (G t).centralBinom.factorization p < ((G t).descFactorial w).factorization p
  change K*2^s*failures.card ≤ _
  have hsub : failures ⊆ small ∪ E ∪ large := by
    intro t ht
    obtain ⟨ht,p,hp,hpow,hfail⟩ := mem_filter.mp ht
    have hwG : w≤G t := by dsimp [G]; omega
    by_cases hpt : p≤T
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨ht,p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,hfail⟩))
    by_cases hmulti : 2≤((G t).descFactorial w).factorization p
    · have hsq := (hp.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr hwG).ne').mpr hmulti
      obtain ⟨i,hi,hdiv⟩ := Erdos396SquareCover.square_offset hp w hwG (by omega) hsq
      have hmod := Nat.modEq_of_dvd' (by omega : i≤G t) hdiv
      have hp2 : p≤p^2 := by nlinarith only [hp.two_le]
      change i%(p^2)=(G t)%(p^2) at hmod
      rw [Nat.mod_eq_of_lt (by omega : i<p^2)] at hmod
      apply mem_union_left _ (mem_union_right _ (hcover t (mem_range.mp ht) p hp (by omega) ?_ ?_))
      · exact (Nat.pow_le_pow_right hp.pos (by omega : 2≤2*s+1)).trans hpow
      · change (G t)%(p^2)<w
        rwa [← hmod]
    · have h1 : ((G t).descFactorial w).factorization p=1 := by omega
      have h0 : (G t).centralBinom.factorization p=0 := by omega
      exact mem_union_right _ (mem_filter.mpr ⟨ht,hwG,p,hp,by omega,hpow,h1,h0⟩)
  have hcard : failures.card ≤ small.card+E.card+large.card := calc
    _ ≤ (small∪E∪large).card := card_le_card hsub
    _ ≤ (small∪E).card+large.card := card_union_le ..
    _ ≤ _ := Nat.add_le_add_right (card_union_le ..) _
  have herr : (K*2^s)*(small.card+E.card)≤N := by
    dsimp only [C] at hsmall hE
    nlinarith only [hsmall,hE]
  have ht := parameter_single_tail hNpos hT hs hA haT hD hw hcT
  change 2^s*large.card≤32*D*w*N*(s+2) at ht
  calc
    _ ≤ K*2^s*(small.card+E.card+large.card) := Nat.mul_le_mul_left _ hcard
    _ = K*(2^s*large.card)+(K*2^s)*(small.card+E.card) := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left K ht) herr

end OMA.RelativePower

#print axioms OMA.RelativePower.relative_power_cutoff
