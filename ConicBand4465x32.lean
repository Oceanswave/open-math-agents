import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve71473a0 : Chart := ⟨71473,16373591,9849744,27438037464186655320509442360,7952328066323453970921542909,83624026922409990622695042267847,90947750700821482164948571,26359259528351635935026514,399970361223,110865853651622652713481232997662886558267,5324703416353,1475928836053316282467211254216454947848324,303264,63,4⟩
private def box71473a0 := curve71473a0.asBox
private theorem pass71473a0 : window curve71473a0 box71473a0 qs29 0 5=true := by decide +kernel
private theorem no71473a0 {u v:ℤ} : ¬ Parameters curve71473a0 u v := by
  apply misses (b:=box71473a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71473a0
private def shape71473o0 : Shape 71473:=primeShape curve71473a0 (by
  constructor
  · change Nat.Prime 71473;norm_num
  · decide +kernel) no71473a0
theorem viaConic71473 : PowerfulEuclid.Cube.Primitive.SquareGoal 71473:=squareGoal (by decide +kernel) (clearNorm 71473 71473 (by norm_num) (by decide) (by decide) [shape71473o0] (by decide +kernel))
private def curve71537a0 : Chart := ⟨71537,4268833,18651292,532845053969,39893216256,642099979941343,-210984183725,-15796032271,2753,-699935190204392659,-6639,1687929432534312700,303061,31,18⟩
private def box71537a0 := curve71537a0.asBox
private theorem pass71537a0 : window curve71537a0 box71537a0 qs29 0 19=true := by decide +kernel
private theorem no71537a0 {u v:ℤ} : ¬ Parameters curve71537a0 u v := by
  apply misses (b:=box71537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71537a0
private def shape71537o0 : Shape 71537:=primeShape curve71537a0 (by
  constructor
  · change Nat.Prime 71537;norm_num
  · decide +kernel) no71537a0
theorem viaConic71537 : PowerfulEuclid.Cube.Primitive.SquareGoal 71537:=squareGoal (by decide +kernel) (clearNorm 71537 71537 (by norm_num) (by decide) (by decide) [shape71537o0] (by decide +kernel))
private def curve71569a0 : Chart := ⟨71569,14480180,12526353,579456772,22575917,2127650908734,66700735,2598693,-39,-9551565475540,1096,268423481056201,302959,55,4⟩
private def box71569a0 := curve71569a0.asBox
private theorem pass71569a0 : window curve71569a0 box71569a0 qs29 0 5=true := by decide +kernel
private theorem no71569a0 {u v:ℤ} : ¬ Parameters curve71569a0 u v := by
  apply misses (b:=box71569a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71569a0
private def shape71569o0 : Shape 71569:=primeShape curve71569a0 (by
  constructor
  · change Nat.Prime 71569;norm_num
  · decide +kernel) no71569a0
theorem viaConic71569 : PowerfulEuclid.Cube.Primitive.SquareGoal 71569:=squareGoal (by decide +kernel) (clearNorm 71569 71569 (by norm_num) (by decide) (by decide) [shape71569o0] (by decide +kernel))
private def curve71633a0 : Chart := ⟨71633,18837884,3564209,4822059802774669191,1612090426032994250,18266181410368499333552,-1890410967540534830,-631994115934914589,-28326760,202846867591661737350994901757,22100413,-158260229886229125807346596989,302756,15,15⟩
private def box71633a0 := curve71633a0.asBox
private theorem pass71633a0 : window curve71633a0 box71633a0 qs29 0 16=true := by decide +kernel
private theorem no71633a0 {u v:ℤ} : ¬ Parameters curve71633a0 u v := by
  apply misses (b:=box71633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71633a0
private def shape71633o0 : Shape 71633:=primeShape curve71633a0 (by
  constructor
  · change Nat.Prime 71633;norm_num
  · decide +kernel) no71633a0
theorem viaConic71633 : PowerfulEuclid.Cube.Primitive.SquareGoal 71633:=squareGoal (by decide +kernel) (clearNorm 71633 71633 (by norm_num) (by decide) (by decide) [shape71633o0] (by decide +kernel))
private def curve71713a0 : Chart := ⟨71713,19198476,469961,6523175308327885,434336178992724,28471832268678096138,1112031389026,74042999245,163164,791949987052059515803,1320163,6407682275236008228292,302503,13,11⟩
private def box71713a0 := curve71713a0.asBox
private theorem pass71713a0 : window curve71713a0 box71713a0 qs29 0 12=true := by decide +kernel
private theorem no71713a0 {u v:ℤ} : ¬ Parameters curve71713a0 u v := by
  apply misses (b:=box71713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71713a0
private def shape71713o0 : Shape 71713:=primeShape curve71713a0 (by
  constructor
  · change Nat.Prime 71713;norm_num
  · decide +kernel) no71713a0
theorem viaConic71713 : PowerfulEuclid.Cube.Primitive.SquareGoal 71713:=squareGoal (by decide +kernel) (clearNorm 71713 71713 (by norm_num) (by decide) (by decide) [shape71713o0] (by decide +kernel))
private def curve71761a0 : Chart := ⟨71761,18878041,3628080,938344330694679173395295,705756465010812861009,4076409344613948108319450352,-126569851781463150769754,-95196921053593034023,1975646508,-1086313225041160630184027381279049997,-30822711373,16947930138581496760903883240580800110,302351,29,5⟩
private def box71761a0 := curve71761a0.asBox
private theorem pass71761a0 : window curve71761a0 box71761a0 qs29 0 6=true := by decide +kernel
private theorem no71761a0 {u v:ℤ} : ¬ Parameters curve71761a0 u v := by
  apply misses (b:=box71761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71761a0
private def shape71761o0 : Shape 71761:=primeShape curve71761a0 (by
  constructor
  · change Nat.Prime 71761;norm_num
  · decide +kernel) no71761a0
theorem viaConic71761 : PowerfulEuclid.Cube.Primitive.SquareGoal 71761:=squareGoal (by decide +kernel) (clearNorm 71761 71761 (by norm_num) (by decide) (by decide) [shape71761o0] (by decide +kernel))
private def curve71777a0 : Chart := ⟨71777,15038993,11984128,316272512103555804707,31872290181696922517,1116888430182947700162404,140865854078352125980,14195724275930006223,-203834681,-101398645762922806199375330007719,87120940,43338774786773660089410428459339,302300,16,14⟩
private def box71777a0 := curve71777a0.asBox
private theorem pass71777a0 : window curve71777a0 box71777a0 qs29 0 15=true := by decide +kernel
private theorem no71777a0 {u v:ℤ} : ¬ Parameters curve71777a0 u v := by
  apply misses (b:=box71777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71777a0
private def shape71777o0 : Shape 71777:=primeShape curve71777a0 (by
  constructor
  · change Nat.Prime 71777;norm_num
  · decide +kernel) no71777a0
theorem viaConic71777 : PowerfulEuclid.Cube.Primitive.SquareGoal 71777:=squareGoal (by decide +kernel) (clearNorm 71777 71777 (by norm_num) (by decide) (by decide) [shape71777o0] (by decide +kernel))
private def curve71809a0 : Chart := ⟨71809,18634023,4801940,14002013152,4690205667,51114558341745,-180827691,-60571223,-1023,675296815728577,1535,-1013275280687552,302199,19,12⟩
private def box71809a0 := curve71809a0.asBox
private theorem pass71809a0 : window curve71809a0 box71809a0 qs29 0 13=true := by decide +kernel
private theorem no71809a0 {u v:ℤ} : ¬ Parameters curve71809a0 u v := by
  apply misses (b:=box71809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71809a0
private def shape71809o0 : Shape 71809:=primeShape curve71809a0 (by
  constructor
  · change Nat.Prime 71809;norm_num
  · decide +kernel) no71809a0
theorem viaConic71809 : PowerfulEuclid.Cube.Primitive.SquareGoal 71809:=squareGoal (by decide +kernel) (clearNorm 71809 71809 (by norm_num) (by decide) (by decide) [shape71809o0] (by decide +kernel))
private def shape71873o0 : Shape 71873:=badShape 71873 41 1507961 19209436 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape71873o1 : Shape 71873:=badShape 71873 41 10649756 16057991 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic71873 : PowerfulEuclid.Cube.Primitive.SquareGoal 71873:=squareGoal (by decide +kernel) (clearNorm 71873 41 (by norm_num) (by decide) (by decide) [shape71873o0,shape71873o1] (by decide +kernel))
private def ws : Array ℕ:=#[199,3,0,11,3,37,0,3,0,5,3,7,0,3,5,43,3,0,7,3,0,0,3,0,5,3,181,0,3,5,23,3]
private def accepted : List ℕ:=[71473,71537,71569,71633,71713,71761,71777,71809,71873]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4465+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4465 {b : ℕ} (lo : 71441≤b) (hi : b<71953) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4465,by omega⟩
  have eq : 16*(4465+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic71473
  · exact viaConic71537
  · exact viaConic71569
  · exact viaConic71633
  · exact viaConic71713
  · exact viaConic71761
  · exact viaConic71777
  · exact viaConic71809
  · exact viaConic71873
#print axioms conicRange4465
end PrimeQuartic191889.AllSmall
