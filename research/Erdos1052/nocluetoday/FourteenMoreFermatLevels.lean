import FiftyFermatLevels
import ForcedSmallPrimes

/-! Fourteen further Fermat levels are impossible in the exponent-seven branch.
The finite tree in `ForcedSmallPrimes` gives the small divisors 11 and 13.
In thirteen of the listed levels, two distinct primes would have successors
with a common simple prime factor. The remaining level exceeds the budget
of seven factors of three. All Fermat factor and primality claims are
checked by the kernel. Table source: https://www.fermatsearch.org/factors/faclist.php.
The three source files are distributed together on this research branch. -/
namespace SevenLevelExclusion

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_27 {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hm : m % (2 * 2^27) = 2^27) : False := by
  have h0 : 151413703311361 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 251 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (251 : ℕ) ≠ 13) (C.unique (q := 7) h1 h13 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_64 {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hm : m % (2 * 2^64) = 2^64) : False := by
  have h0 : 2634732075339197803231444993 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide : (2634732075339197803231444993 : ℕ) ≠ 13) (C.unique (q := 7) h0 h13 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_66 {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hm : m % (2 * 2^66) = 2^66) : False := by
  have h0 : 4457323664018586376077313 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide : (4457323664018586376077313 : ℕ) ≠ 13) (C.unique (q := 7) h0 h13 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_93 {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hm : m % (2 * 2^93) = 2^93) : False := by
  have h0 : 7316007754729683197725441917976577 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 41 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (41 : ℕ) ≠ 13) (C.unique (q := 7) h1 h13 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_144 {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hm : m % (2 * 2^144) = 2^144) : False := by
  have h0 : 3032901347000164747248857685080177164813336577 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 167 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (167 : ℕ) ≠ 13) (C.unique (q := 7) h1 h13 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_166 {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hm : m % (2 * 2^166) = 2^166) : False := by
  have h0 : 8005705634611551271269985633916919970948098093294822472135213057 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide : (8005705634611551271269985633916919970948098093294822472135213057 : ℕ) ≠ 13) (C.unique (q := 7) h0 h13 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_207 {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hm : m % (2 * 2^207) = 2^207) : False := by
  have h0 : 2468256835981809063232453773836025757474103798450369795022913537 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide : (2468256835981809063232453773836025757474103798450369795022913537 : ℕ) ≠ 13) (C.unique (q := 7) h0 h13 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_299 {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hm : m % (2 * 2^299) = 2^299) : False := by
  have h0 : 8877983111156101952496236720535971321424093625903297524052496806812273195606595823109462257846294937601 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 139 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (139 : ℕ) ≠ 13) (C.unique (q := 7) h1 h13 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_431 {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hm : m % (2 * 2^431) = 2^431) : False := by
  have h0 : 255941146819932885714285620421822890623684557958553086878118724595939607868854061161922859864328334493177722440503379294389170785946173441 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 977 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h2 : 163 ∈ P := C.child h1 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have h3 : 41 ∈ P := C.child h2 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (41 : ℕ) ≠ 13) (C.unique (q := 7) h3 h13 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_480 {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hm : m % (2 * 2^480) = 2^480) : False := by
  have h0 : 283403264262669677217939423810955702603540644222494585324778425150068513881709235180235551690329800020295944364397153454166968101161591081621787858457067521 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide : (283403264262669677217939423810955702603540644222494585324778425150068513881709235180235551690329800020295944364397153454166968101161591081621787858457067521 : ℕ) ≠ 13) (C.unique (q := 7) h0 h13 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_579 {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hm : m % (2 * 2^579) = 2^579) : False := by
  have h0 : 505395440988231174677971517424629443726522509578216061723465715571347273063493032144068749286408577597722580820826973974567487443454324584858123107908257184737420798087904466279858177 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide : (505395440988231174677971517424629443726522509578216061723465715571347273063493032144068749286408577597722580820826973974567487443454324584858123107908257184737420798087904466279858177 : ℕ) ≠ 13) (C.unique (q := 7) h0 h13 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_620 {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hm : m % (2 * 2^620) = 2^620) : False := by
  have h0 : 702030860782307454136709638627290976887514132878326421919415115610371621458906237625688508957378676524890103733913816530340815819056940165880395360921095103554285550346343941558741226804746387457 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 503 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (503 : ℕ) ≠ 13) (C.unique (q := 7) h1 h13 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_666 {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hm : m % (2 * 2^666) = 2^666) : False := by
  have h0 : 266896738755652501605591109730564695224046518097201620134749809921816555525589965014364930281470086850850680147625232237757821357251029725986848655614328870628739715437786780853313347604998847020435389182380081153 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : 17 ∈ P := C.child h0 (by norm_num) (by decide) (by decide) (by decide +kernel)
  apply budget_of_list C [5, 11, 23, 137, 266896738755652501605591109730564695224046518097201620134749809921816555525589965014364930281470086850850680147625232237757821357251029725986848655614328870628739715437786780853313347604998847020435389182380081153, 17] _ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact C.h5
  · exact h11
  · exact C.h23
  · exact C.h137
  · exact h0
  · exact h1

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem level_885 {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hm : m % (2 * 2^885) = 2^885) : False := by
  have h0 : 17106629889460279264863661995685827935467506444346743514136598568344760944949294704104500412000415293844958788903935435761839377552045828162873336862105657778563605323501604084820929028956945878499311922580078875666370618979491893196562584660667576126335124303056674563817473 ∈ P := level_member C hm (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact (by decide : (17106629889460279264863661995685827935467506444346743514136598568344760944949294704104500412000415293844958788903935435761839377552045828162873336862105657778563605323501604084820929028956945878499311922580078875666370618979491893196562584660667576126335124303056674563817473 : ℕ) ≠ 13) (C.unique (q := 7) h0 h13 (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 15000 in
theorem excludes_fourteen {m : ℕ} {P : Finset ℕ} (C : Support m P) (h11 : 11 ∈ P) (h13 : 13 ∈ P) {t : ℕ}
    (ht : t ∈ ([27, 64, 66, 93, 144, 166, 207, 299, 431, 480, 579, 620, 666, 885] : List ℕ)) :
    m % (2 * 2^t) ≠ 2^t := by
  intro hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact level_27 C h11 h13 hm
  · exact level_64 C h11 h13 hm
  · exact level_66 C h11 h13 hm
  · exact level_93 C h11 h13 hm
  · exact level_144 C h11 h13 hm
  · exact level_166 C h11 h13 hm
  · exact level_207 C h11 h13 hm
  · exact level_299 C h11 h13 hm
  · exact level_431 C h11 h13 hm
  · exact level_480 C h11 h13 hm
  · exact level_579 C h11 h13 hm
  · exact level_620 C h11 h13 hm
  · exact level_666 C h11 h13 hm
  · exact level_885 C h11 h13 hm

end SevenLevelExclusion

namespace SevenLevelExclusion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
set_option maxHeartbeats 1000000 in
theorem support_with_thirteen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (hm : 10 ≤ padicValNat 2 n) (hdiv11 : 11 ∣ n) (hdiv13 : 13 ∣ n) :
    ∃ P : Finset ℕ, 11 ∈ P ∧ 13 ∈ P ∧ Support (padicValNat 2 n) P := by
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
  generalize hset : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  have hmem : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ∣ n → p ∈ P := by
    intro p hp h2 h3 hd
    rw [← hset]
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp,hd,hn0⟩⟩,
      fun hh => h3 (Finset.mem_singleton.mp hh)⟩
  have h11 := hmem 11 (by decide) (by decide) (by decide) hdiv11
  have h13 := hmem 13 (by decide) (by decide) (by decide) hdiv13
  generalize padicValNat 2 n = m at E hm ⊢

  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h547d : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547 := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
  have h137 := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547 (by norm_num)
  have h23 := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137 (by norm_num)
  obtain ⟨h5, h7⟩ := ThreeSevenSmall.small_mem hP h3P E (by omega)
  refine ⟨P, h11, h13, h5, h7, h23, h137, h547, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun q hq h2 h3 hd => S2 q hq h2 (hn3 h3) hd
  · exact fun hp hq h2 h3 hd => S1 _ hq h2 (hn3 h3) _ hp hd
  · exact fun hp hu hq h2 h3 hd hd' => S3 _ hq h2 (hn3 h3) _ hp _ hu hd hd'
  · exact fun hp hq h2 h3 => S6 _ hq h2 (hn3 h3) _ hp
  · exact S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
  · exact fun hd => OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.budget_kernel3 hP h3P E
      (Finset.Subset.rfl) (hd.mul_left _)

theorem fourteen_more {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hcore : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 7)
    (hpos : 0 < padicValNat 2 n) (hbig : 1048576 ∣ padicValNat 2 n)
    (ht : t ∈ ([27, 64, 66, 93, 144, 166, 207, 299, 431, 480, 579, 620, 666, 885] : List ℕ)) : padicValNat 2 n % (2*2^t) ≠ 2^t := by
  obtain ⟨h11,h13⟩ := OneSeed.eleven_thirteen_dvd hn hcore he hpos hbig
  have hm : 10 ≤ padicValNat 2 n := (by decide : 10 ≤ 1048576).trans (Nat.le_of_dvd hpos hbig)
  obtain ⟨P,h11P,h13P,C⟩ := support_with_thirteen hn hcore he hm h11 h13
  exact excludes_fourteen C h11P h13P ht
#print axioms fourteen_more
end SevenLevelExclusion
