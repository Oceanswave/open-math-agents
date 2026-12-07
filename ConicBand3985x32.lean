import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve63761a0 : Chart := ⟨63761,11434084,11334895,14630062775054626260103,30938321984922688000,49366637859571849872592966,-3177586365336938094272,-6719669738760044233,121673433,-1304609347362956749633320401416793,2611637681,-28002554432387190315536362761180104,330378,24,11⟩
private def box63761a0 := curve63761a0.asBox
private theorem pass63761a0 : window curve63761a0 box63761a0 qs29 0 12=true := by decide +kernel
private theorem no63761a0 {u v:ℤ} : ¬ Parameters curve63761a0 u v := by
  apply misses (b:=box63761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63761a0
private def shape63761o0 : Shape 63761:=primeShape curve63761a0 (by
  constructor
  · change Nat.Prime 63761;norm_num
  · decide +kernel) no63761a0
theorem viaConic63761 : PowerfulEuclid.Cube.Primitive.SquareGoal 63761:=squareGoal (by decide +kernel) (clearNorm 63761 63761 (by norm_num) (by decide) (by decide) [shape63761o0] (by decide +kernel))
private def curve63793a0 : Chart := ⟨63793,15784524,3233791,5932840043185,41156593884,23536929328396974,388563389941,2695495837,11074,17070787748781032697,43923,67708164194483411518,330254,17,11⟩
private def box63793a0 := curve63793a0.asBox
private theorem pass63793a0 : window curve63793a0 box63793a0 qs29 0 12=true := by decide +kernel
private theorem no63793a0 {u v:ℤ} : ¬ Parameters curve63793a0 u v := by
  apply misses (b:=box63793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63793a0
private def shape63793o0 : Shape 63793:=primeShape curve63793a0 (by
  constructor
  · change Nat.Prime 63793;norm_num
  · decide +kernel) no63793a0
theorem viaConic63793 : PowerfulEuclid.Cube.Primitive.SquareGoal 63793:=squareGoal (by decide +kernel) (clearNorm 63793 63793 (by norm_num) (by decide) (by decide) [shape63793o0] (by decide +kernel))
private def curve63809a0 : Chart := ⟨63809,10087495,12571652,162581909749,139798359,515819587666744,12337007822,10608151,-4459,-174531138532217837,4656,182241978247590547,330192,19,15⟩
private def box63809a0 := curve63809a0.asBox
private theorem pass63809a0 : window curve63809a0 box63809a0 qs29 0 16=true := by decide +kernel
private theorem no63809a0 {u v:ℤ} : ¬ Parameters curve63809a0 u v := by
  apply misses (b:=box63809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63809a0
private def shape63809o0 : Shape 63809:=primeShape curve63809a0 (by
  constructor
  · change Nat.Prime 63809;norm_num
  · decide +kernel) no63809a0
theorem viaConic63809 : PowerfulEuclid.Cube.Primitive.SquareGoal 63809:=squareGoal (by decide +kernel) (clearNorm 63809 63809 (by norm_num) (by decide) (by decide) [shape63809o0] (by decide +kernel))
private def curve63841a0 : Chart := ⟨63841,13158161,9330480,30786236575987851369,769757627957158000,109641149295157642806161,15136616913495967394,378465432170316729,-74131091,-3996190549087241461190590831998,-71067771,-3831055917076633003898435767027,330068,17,16⟩
private def box63841a0 := curve63841a0.asBox
private theorem pass63841a0 : window curve63841a0 box63841a0 qs29 0 17=true := by decide +kernel
private theorem no63841a0 {u v:ℤ} : ¬ Parameters curve63841a0 u v := by
  apply misses (b:=box63841a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63841a0
private def shape63841o0 : Shape 63841:=primeShape curve63841a0 (by
  constructor
  · change Nat.Prime 63841;norm_num
  · decide +kernel) no63841a0
theorem viaConic63841 : PowerfulEuclid.Cube.Primitive.SquareGoal 63841:=squareGoal (by decide +kernel) (clearNorm 63841 63841 (by norm_num) (by decide) (by decide) [shape63841o0] (by decide +kernel))
private def curve63857a0 : Chart := ⟨63857,9821473,12803492,150389137421063827,19272550731487263,379821497877869857136,22287245078539902,2856137542957201,-3423165,-192684728584834065384180332,3271942,184172616924781347542769853,330006,24,14⟩
private def box63857a0 := curve63857a0.asBox
private theorem pass63857a0 : window curve63857a0 box63857a0 qs29 0 15=true := by decide +kernel
private theorem no63857a0 {u v:ℤ} : ¬ Parameters curve63857a0 u v := by
  apply misses (b:=box63857a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63857a0
private def shape63857o0 : Shape 63857:=primeShape curve63857a0 (by
  constructor
  · change Nat.Prime 63857;norm_num
  · decide +kernel) no63857a0
theorem viaConic63857 : PowerfulEuclid.Cube.Primitive.SquareGoal 63857:=squareGoal (by decide +kernel) (clearNorm 63857 63857 (by norm_num) (by decide) (by decide) [shape63857o0] (by decide +kernel))
private def shape63937o0 : Shape 63937:=badShape 63937 17 6647993 14736852 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape63937o1 : Shape 63937:=badShape 63937 17 8098948 13992057 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic63937 : PowerfulEuclid.Cube.Primitive.SquareGoal 63937:=squareGoal (by decide +kernel) (clearNorm 63937 17 (by norm_num) (by decide) (by decide) [shape63937o0,shape63937o1] (by decide +kernel))
private def curve64033a0 : Chart := ⟨64033,15603084,4369609,369280757933,58034812500,1374016919927274,184538663993,29001421097,-5177,-3554683508424531616,-6315,-4336068448078214633,329325,26,9⟩
private def box64033a0 := curve64033a0.asBox
private theorem pass64033a0 : window curve64033a0 box64033a0 qs29 0 10=true := by decide +kernel
private theorem no64033a0 {u v:ℤ} : ¬ Parameters curve64033a0 u v := by
  apply misses (b:=box64033a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass64033a0
private def shape64033o0 : Shape 64033:=primeShape curve64033a0 (by
  constructor
  · change Nat.Prime 64033;norm_num
  · decide +kernel) no64033a0
theorem viaConic64033 : PowerfulEuclid.Cube.Primitive.SquareGoal 64033:=squareGoal (by decide +kernel) (clearNorm 64033 64033 (by norm_num) (by decide) (by decide) [shape64033o0] (by decide +kernel))
private def curve64081a0 : Chart := ⟨64081,16056604,2307825,16978350289,2586437500,65714874198678,8333667415,1269529109,1277,41190328258651068,1989,64156274789707889,329140,19,11⟩
private def box64081a0 := curve64081a0.asBox
private theorem pass64081a0 : window curve64081a0 box64081a0 qs29 0 12=true := by decide +kernel
private theorem no64081a0 {u v:ℤ} : ¬ Parameters curve64081a0 u v := by
  apply misses (b:=box64081a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass64081a0
private def shape64081o0 : Shape 64081:=primeShape curve64081a0 (by
  constructor
  · change Nat.Prime 64081;norm_num
  · decide +kernel) no64081a0
theorem viaConic64081 : PowerfulEuclid.Cube.Primitive.SquareGoal 64081:=squareGoal (by decide +kernel) (clearNorm 64081 64081 (by norm_num) (by decide) (by decide) [shape64081o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,0,0,3,0,0,3,7,5,3,0,31,3,5,7,3,0,19,3,0,11,3,13,5,3,29,23,3,5,227,3]
private def accepted : List ℕ:=[63761,63793,63809,63841,63857,63937,64033,64081]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3985+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3985 {b : ℕ} (lo : 63761≤b) (hi : b<64273) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3985,by omega⟩
  have eq : 16*(3985+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic63761
  · exact viaConic63793
  · exact viaConic63809
  · exact viaConic63841
  · exact viaConic63857
  · exact viaConic63937
  · exact viaConic64033
  · exact viaConic64081
#print axioms conicRange3985
end PrimeQuartic191889.AllSmall
