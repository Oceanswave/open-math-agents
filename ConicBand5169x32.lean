import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve82721a0 : Chart := ⟨82721,23322080,4703281,442949203,261568120,1374911141380,62605541,36969507,128,24873875089977,265,51496694522218,271779,26,11⟩
private def box82721a0 := curve82721a0.asBox
private theorem pass82721a0 : window curve82721a0 box82721a0 qs29 0 12=true := by decide +kernel
private theorem no82721a0 {u v:ℤ} : ¬ Parameters curve82721a0 u v := by
  apply misses (b:=box82721a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass82721a0
private def shape82721o0 : Shape 82721:=primeShape curve82721a0 (by
  constructor
  · change Nat.Prime 82721;norm_num
  · decide +kernel) no82721a0
theorem viaConic82721 : PowerfulEuclid.Cube.Primitive.SquareGoal 82721:=squareGoal (by decide +kernel) (clearNorm 82721 82721 (by norm_num) (by decide) (by decide) [shape82721o0] (by decide +kernel))
private def curve82913a0 : Chart := ⟨82913,23846204,1161641,3811081170556569983,1022405996500,18610490539648004285366,-1242021742316294257,-333199535853,-15775361,95679330249477350596265124677,17472306,-105971491618729017338318071801,271307,16,7⟩
private def box82913a0 := curve82913a0.asBox
private theorem pass82913a0 : window curve82913a0 box82913a0 qs29 0 8=true := by decide +kernel
private theorem no82913a0 {u v:ℤ} : ¬ Parameters curve82913a0 u v := by
  apply misses (b:=box82913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass82913a0
private def shape82913o0 : Shape 82913:=primeShape curve82913a0 (by
  constructor
  · change Nat.Prime 82913;norm_num
  · decide +kernel) no82913a0
theorem viaConic82913 : PowerfulEuclid.Cube.Primitive.SquareGoal 82913:=squareGoal (by decide +kernel) (clearNorm 82913 82913 (by norm_num) (by decide) (by decide) [shape82913o0] (by decide +kernel))
private def curve83009a0 : Chart := ⟨83009,20228065,12759248,32747386877965,1468540329984,142904063769783485,-14531384210214,-651652720955,-15839,1004390677192503136187,-127282,8071270545767799998747,271071,22,7⟩
private def box83009a0 := curve83009a0.asBox
private theorem pass83009a0 : window curve83009a0 box83009a0 qs29 0 8=true := by decide +kernel
private theorem no83009a0 {u v:ℤ} : ¬ Parameters curve83009a0 u v := by
  apply misses (b:=box83009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83009a0
private def shape83009o0 : Shape 83009:=primeShape curve83009a0 (by
  constructor
  · change Nat.Prime 83009;norm_num
  · decide +kernel) no83009a0
theorem viaConic83009 : PowerfulEuclid.Cube.Primitive.SquareGoal 83009:=squareGoal (by decide +kernel) (clearNorm 83009 83009 (by norm_num) (by decide) (by decide) [shape83009o0] (by decide +kernel))
private def curve83089a0 : Chart := ⟨83089,19547712,13838905,241532910343925939387,26859710173244080608,972992707828538842042800,108639670986581399650,12081293898463359923,51738707,22643172951942473204553314934555,-216936010,-94940903604999674354593167049493,270876,14,13⟩
private def box83089a0 := curve83089a0.asBox
private theorem pass83089a0 : window curve83089a0 box83089a0 qs29 0 14=true := by decide +kernel
private theorem no83089a0 {u v:ℤ} : ¬ Parameters curve83089a0 u v := by
  apply misses (b:=box83089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83089a0
private def shape83089o0 : Shape 83089:=primeShape curve83089a0 (by
  constructor
  · change Nat.Prime 83089;norm_num
  · decide +kernel) no83089a0
theorem viaConic83089 : PowerfulEuclid.Cube.Primitive.SquareGoal 83089:=squareGoal (by decide +kernel) (clearNorm 83089 83089 (by norm_num) (by decide) (by decide) [shape83089o0] (by decide +kernel))
private def curve83137a0 : Chart := ⟨83137,13561992,19766017,1086571462127,12371963972,3934245923820988,-72665601441,-827388013,-1774,466751472832192339,3781,-994806831329492240,270758,103,1⟩
private def box83137a0 := curve83137a0.asBox
private theorem pass83137a0 : window curve83137a0 box83137a0 qs29 0 2=true := by decide +kernel
private theorem no83137a0 {u v:ℤ} : ¬ Parameters curve83137a0 u v := by
  apply misses (b:=box83137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83137a0
private def shape83137o0 : Shape 83137:=primeShape curve83137a0 (by
  constructor
  · change Nat.Prime 83137;norm_num
  · decide +kernel) no83137a0
theorem viaConic83137 : PowerfulEuclid.Cube.Primitive.SquareGoal 83137:=squareGoal (by decide +kernel) (clearNorm 83137 83137 (by norm_num) (by decide) (by decide) [shape83137o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,0,3,11,37,3,31,7,3,13,5,3,19,0,3,5,23,3,149,0,3,7,13,3,0,5,3,0,7,3,5,19]
private def accepted : List ℕ:=[82721,82913,83009,83089,83137]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5169+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5169 {b : ℕ} (lo : 82705≤b) (hi : b<83217) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5169,by omega⟩
  have eq : 16*(5169+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact viaConic82721
  · exact viaConic82913
  · exact viaConic83009
  · exact viaConic83089
  · exact viaConic83137
#print axioms conicRange5169
end PrimeQuartic191889.AllSmall
