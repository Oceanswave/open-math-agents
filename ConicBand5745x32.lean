import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve91921a0 : Chart := ⟨91921,27581356,3994065,497292660175,54557766594,2553829361745872,237688427446,26076696451,-4080,-4980214254037771439,9121,11133464267421204239,251111,19,6⟩
private def box91921a0 := curve91921a0.asBox
private theorem pass91921a0 : window curve91921a0 box91921a0 qs29 0 7=true := by decide +kernel
private theorem no91921a0 {u v:ℤ} : ¬ Parameters curve91921a0 u v := by
  apply misses (b:=box91921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass91921a0
private def shape91921o0 : Shape 91921:=primeShape curve91921a0 (by
  constructor
  · change Nat.Prime 91921;norm_num
  · decide +kernel) no91921a0
theorem viaConic91921 : PowerfulEuclid.Cube.Primitive.SquareGoal 91921:=squareGoal (by decide +kernel) (clearNorm 91921 91921 (by norm_num) (by decide) (by decide) [shape91921o0] (by decide +kernel))
private def curve91937a0 : Chart := ⟨91937,4865263,27448472,24943917956098955317081819016604527594728013,1473576383414753317931089245006216504313029,31603214398914116407172001936749529268791726376,8192895905752553836269005603552037292898396,484000065256007353246440999368144709449345,1257872618577983652,13056918356972241790281874099228299351635841644975428760949274721,151062310799781103649,1568050873989213631043986397173429175349032393212704952082437381664,251079,95,4⟩
private def box91937a0 := curve91937a0.asBox
private theorem pass91937a0 : window curve91937a0 box91937a0 qs29 0 5=true := by decide +kernel
private theorem no91937a0 {u v:ℤ} : ¬ Parameters curve91937a0 u v := by
  apply misses (b:=box91937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass91937a0
private def curve91937a1 : Chart := ⟨91937,4865263,27448472,3110717082887590504280929676198219733261241024332202004890113893852,183767411234095817543920193716629381751488433730469979520772580473,3941187550323230876164768074070074099674875423355325262781704043610151,1292575390380928903091910050492357177388099943485840131181373316959,76359638946885112647820692917736583800155221804096545690144096854,2422868334036694344947198761068,3967822949441944510728892528073540373786022959694396585627038733877742830390290856710263325747191949,-15904131618817792106313068788679,-26045483999930298095008324221231007200382928686566033790817803633376725530810357664291352612636665829,251079,31,14⟩
private def box91937a1 := curve91937a1.asBox
private theorem pass91937a1 : window curve91937a1 box91937a1 qs29 0 15=true := by decide +kernel
private theorem no91937a1 {u v:ℤ} : ¬ Parameters curve91937a1 u v := by
  apply misses (b:=box91937a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass91937a1
private def shape91937o0 : Shape 91937:=doubleShape curve91937a0 curve91937a1 89 1033 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no91937a0 no91937a1
private def shape91937o1 : Shape 91937:=badShape 91937 89 10480367 25831208 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic91937 : PowerfulEuclid.Cube.Primitive.SquareGoal 91937:=squareGoal (by decide +kernel) (clearNorm 91937 89 (by norm_num) (by decide) (by decide) [shape91937o0,shape91937o1] (by decide +kernel))
private def curve91969a0 : Chart := ⟨91969,22781665,16090272,7308486190334303,163778688239905,34318053751151639880,775540244204772,17379380704187,-73343,-267090369401112575676248,-7788200,-28361987033114884336361407,251013,104,1⟩
private def box91969a0 := curve91969a0.asBox
private theorem pass91969a0 : window curve91969a0 box91969a0 qs29 0 2=true := by decide +kernel
private theorem no91969a0 {u v:ℤ} : ¬ Parameters curve91969a0 u v := by
  apply misses (b:=box91969a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass91969a0
private def shape91969o0 : Shape 91969:=primeShape curve91969a0 (by
  constructor
  · change Nat.Prime 91969;norm_num
  · decide +kernel) no91969a0
theorem viaConic91969 : PowerfulEuclid.Cube.Primitive.SquareGoal 91969:=squareGoal (by decide +kernel) (clearNorm 91969 91969 (by norm_num) (by decide) (by decide) [shape91969o0] (by decide +kernel))
private def curve92033a0 : Chart := ⟨92033,19040231,20420476,386221161241871522005,60617608638786256561,1346865433882920767949308,-41899655592764608536,-6576172358488529339,-46744724,6830164995517095189517945776071,435701963,-63663148297991546043374349549303,250882,34,5⟩
private def box92033a0 := curve92033a0.asBox
private theorem pass92033a0 : window curve92033a0 box92033a0 qs29 0 6=true := by decide +kernel
private theorem no92033a0 {u v:ℤ} : ¬ Parameters curve92033a0 u v := by
  apply misses (b:=box92033a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92033a0
private def shape92033o0 : Shape 92033:=primeShape curve92033a0 (by
  constructor
  · change Nat.Prime 92033;norm_num
  · decide +kernel) no92033a0
theorem viaConic92033 : PowerfulEuclid.Cube.Primitive.SquareGoal 92033:=squareGoal (by decide +kernel) (clearNorm 92033 92033 (by norm_num) (by decide) (by decide) [shape92033o0] (by decide +kernel))
private def curve92177a0 : Chart := ⟨92177,24945937,12684292,11505004187024441132663,1273431579195849728,57459553310334363029248463,4268108438949956282167,472415653331185479,-1253294164,-26715538137491609205430907670097297,422017513,8995832971293450445879406287785990,250588,12,11⟩
private def box92177a0 := curve92177a0.asBox
private theorem pass92177a0 : window curve92177a0 box92177a0 qs29 0 12=true := by decide +kernel
private theorem no92177a0 {u v:ℤ} : ¬ Parameters curve92177a0 u v := by
  apply misses (b:=box92177a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92177a0
private def shape92177o0 : Shape 92177:=primeShape curve92177a0 (by
  constructor
  · change Nat.Prime 92177;norm_num
  · decide +kernel) no92177a0
theorem viaConic92177 : PowerfulEuclid.Cube.Primitive.SquareGoal 92177:=squareGoal (by decide +kernel) (clearNorm 92177 92177 (by norm_num) (by decide) (by decide) [shape92177o0] (by decide +kernel))
private def curve92353a0 : Chart := ⟨92353,23224031,15758496,179399383751598373825,26241405357036778369,763597288052353522893528,-56088245857352954629,-8204233284022216068,-9502552,2268587543269475916462622389695,1278238287,-305159651346113472975147891106682,250230,117,1⟩
private def box92353a0 := curve92353a0.asBox
private theorem pass92353a0 : window curve92353a0 box92353a0 qs29 0 2=true := by decide +kernel
private theorem no92353a0 {u v:ℤ} : ¬ Parameters curve92353a0 u v := by
  apply misses (b:=box92353a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92353a0
private def shape92353o0 : Shape 92353:=primeShape curve92353a0 (by
  constructor
  · change Nat.Prime 92353;norm_num
  · decide +kernel) no92353a0
theorem viaConic92353 : PowerfulEuclid.Cube.Primitive.SquareGoal 92353:=squareGoal (by decide +kernel) (clearNorm 92353 92353 (by norm_num) (by decide) (by decide) [shape92353o0] (by decide +kernel))
private def curve92369a0 : Chart := ⟨92369,23710700,15029903,2583,100,12255350,1214,47,0,1,1,5759966,250197,18,8⟩
private def box92369a0 := curve92369a0.asBox
private theorem pass92369a0 : window curve92369a0 box92369a0 qs29 0 9=true := by decide +kernel
private theorem no92369a0 {u v:ℤ} : ¬ Parameters curve92369a0 u v := by
  apply misses (b:=box92369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92369a0
private def shape92369o0 : Shape 92369:=primeShape curve92369a0 (by
  constructor
  · change Nat.Prime 92369;norm_num
  · decide +kernel) no92369a0
theorem viaConic92369 : PowerfulEuclid.Cube.Primitive.SquareGoal 92369:=squareGoal (by decide +kernel) (clearNorm 92369 92369 (by norm_num) (by decide) (by decide) [shape92369o0] (by decide +kernel))
private def curve92401a0 : Chart := ⟨92401,24839100,13112351,4098827,618750,18473953080,-1916012,-289237,-3,25907155234,28,-241800115517,250132,13,11⟩
private def box92401a0 := curve92401a0.asBox
private theorem pass92401a0 : window curve92401a0 box92401a0 qs29 0 12=true := by decide +kernel
private theorem no92401a0 {u v:ℤ} : ¬ Parameters curve92401a0 u v := by
  apply misses (b:=box92401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92401a0
private def shape92401o0 : Shape 92401:=primeShape curve92401a0 (by
  constructor
  · change Nat.Prime 92401;norm_num
  · decide +kernel) no92401a0
theorem viaConic92401 : PowerfulEuclid.Cube.Primitive.SquareGoal 92401:=squareGoal (by decide +kernel) (clearNorm 92401 92401 (by norm_num) (by decide) (by decide) [shape92401o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,0,3,0,5,3,19,0,3,5,11,3,7,181,3,23,0,3,13,5,3,11,53,3,5,19,3,0,0,3,0,13]
private def accepted : List ℕ:=[91921,91937,91969,92033,92177,92353,92369,92401]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5745+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5745 {b : ℕ} (lo : 91921≤b) (hi : b<92433) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5745,by omega⟩
  have eq : 16*(5745+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic91921
  · exact viaConic91937
  · exact viaConic91969
  · exact viaConic92033
  · exact viaConic92177
  · exact viaConic92353
  · exact viaConic92369
  · exact viaConic92401
#print axioms conicRange5745
end PrimeQuartic191889.AllSmall
