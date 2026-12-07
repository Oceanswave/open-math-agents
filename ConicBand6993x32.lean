import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape111889o0 : Shape 111889:=badShape 111889 41 6178760 36913113 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape111889o1 : Shape 111889:=badShape 111889 41 25264080 27613063 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic111889 : PowerfulEuclid.Cube.Primitive.SquareGoal 111889:=squareGoal (by decide +kernel) (clearNorm 111889 41 (by norm_num) (by decide) (by decide) [shape111889o0,shape111889o1] (by decide +kernel))
private def curve111953a0 : Chart := ⟨111953,37413956,1831921,23624539207437014038071,16280271851831745928000,97753789469198781054905986,33608418033146363042,23160417110585709831,-696993306,-96927482549410537923580937382295,-1561699013,-217177916239541561403540107077506,216596,27,6⟩
private def box111953a0 := curve111953a0.asBox
private theorem pass111953a0 : window curve111953a0 box111953a0 qs29 0 7=true := by decide +kernel
private theorem no111953a0 {u v:ℤ} : ¬ Parameters curve111953a0 u v := by
  apply misses (b:=box111953a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass111953a0
private def shape111953o0 : Shape 111953:=primeShape curve111953a0 (by
  constructor
  · change Nat.Prime 111953;norm_num
  · decide +kernel) no111953a0
theorem viaConic111953 : PowerfulEuclid.Cube.Primitive.SquareGoal 111953:=squareGoal (by decide +kernel) (clearNorm 111953 111953 (by norm_num) (by decide) (by decide) [shape111953o0] (by decide +kernel))
private def curve112097a0 : Chart := ⟨112097,34073588,15734423,321909703224338,7345303543513,1858670899582027576,-77914089390093,-1777835930866,-76817,34557456761960581337906,-100968,45422202043058645567071,216387,28,3⟩
private def box112097a0 := curve112097a0.asBox
private theorem pass112097a0 : window curve112097a0 box112097a0 qs29 0 4=true := by decide +kernel
private theorem no112097a0 {u v:ℤ} : ¬ Parameters curve112097a0 u v := by
  apply misses (b:=box112097a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass112097a0
private def shape112097o0 : Shape 112097:=primeShape curve112097a0 (by
  constructor
  · change Nat.Prime 112097;norm_num
  · decide +kernel) no112097a0
theorem viaConic112097 : PowerfulEuclid.Cube.Primitive.SquareGoal 112097:=squareGoal (by decide +kernel) (clearNorm 112097 112097 (by norm_num) (by decide) (by decide) [shape112097o0] (by decide +kernel))
private def curve112129a0 : Chart := ⟨112129,22412008,30124575,8981468520333085983992101,202435952892991732693476,41200032397226458732362099740,-3459647433198190516718709,-77978008076044036088183,-15718060595,249448563332339581672168007382520153029,-36457831289,578592605766313888310896775749147455604,216341,17,7⟩
private def box112129a0 := curve112129a0.asBox
private theorem pass112129a0 : window curve112129a0 box112129a0 qs29 0 8=true := by decide +kernel
private theorem no112129a0 {u v:ℤ} : ¬ Parameters curve112129a0 u v := by
  apply misses (b:=box112129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass112129a0
private def shape112129o0 : Shape 112129:=primeShape curve112129a0 (by
  constructor
  · change Nat.Prime 112129;norm_num
  · decide +kernel) no112129a0
theorem viaConic112129 : PowerfulEuclid.Cube.Primitive.SquareGoal 112129:=squareGoal (by decide +kernel) (clearNorm 112129 112129 (by norm_num) (by decide) (by decide) [shape112129o0] (by decide +kernel))
private def curve112241a0 : Chart := ⟨112241,37579295,1346636,7342699311,52987285,44999367464740,865190843,6243496,730,3870663700944539,399,2115609337913522,216179,12,5⟩
private def box112241a0 := curve112241a0.asBox
private theorem pass112241a0 : window curve112241a0 box112241a0 qs29 0 6=true := by decide +kernel
private theorem no112241a0 {u v:ℤ} : ¬ Parameters curve112241a0 u v := by
  apply misses (b:=box112241a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass112241a0
private def shape112241o0 : Shape 112241:=primeShape curve112241a0 (by
  constructor
  · change Nat.Prime 112241;norm_num
  · decide +kernel) no112241a0
theorem viaConic112241 : PowerfulEuclid.Cube.Primitive.SquareGoal 112241:=squareGoal (by decide +kernel) (clearNorm 112241 112241 (by norm_num) (by decide) (by decide) [shape112241o0] (by decide +kernel))
private def curve112289a0 : Chart := ⟨112289,2692888,37531055,6306193256374598758543,339417174485234538,10340710907943589647100330,-234284116429374070778,-12609834426632141,-119378945,45862075368168030486959944429499,-579285019,222545216838937967962702054881464,216110,20,13⟩
private def box112289a0 := curve112289a0.asBox
private theorem pass112289a0 : window curve112289a0 box112289a0 qs29 0 14=true := by decide +kernel
private theorem no112289a0 {u v:ℤ} : ¬ Parameters curve112289a0 u v := by
  apply misses (b:=box112289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass112289a0
private def shape112289o0 : Shape 112289:=primeShape curve112289a0 (by
  constructor
  · change Nat.Prime 112289;norm_num
  · decide +kernel) no112289a0
theorem viaConic112289 : PowerfulEuclid.Cube.Primitive.SquareGoal 112289:=squareGoal (by decide +kernel) (clearNorm 112289 112289 (by norm_num) (by decide) (by decide) [shape112289o0] (by decide +kernel))
private def curve112337a0 : Chart := ⟨112337,31568537,20520128,97243849486433889,1755997724311391,539831707628428462544,39830373044837122,719243888375327,830896,183720360741903618212688535,-8113881,-1794069467583040081607310016,216041,25,4⟩
private def box112337a0 := curve112337a0.asBox
private theorem pass112337a0 : window curve112337a0 box112337a0 qs29 0 5=true := by decide +kernel
private theorem no112337a0 {u v:ℤ} : ¬ Parameters curve112337a0 u v := by
  apply misses (b:=box112337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass112337a0
private def shape112337o0 : Shape 112337:=primeShape curve112337a0 (by
  constructor
  · change Nat.Prime 112337;norm_num
  · decide +kernel) no112337a0
theorem viaConic112337 : PowerfulEuclid.Cube.Primitive.SquareGoal 112337:=squareGoal (by decide +kernel) (clearNorm 112337 112337 (by norm_num) (by decide) (by decide) [shape112337o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,5,3,7,0,3,5,47,3,23,7,3,19,0,3,0,5,3,13,151,3,5,0,3,7,0,3,11,0,3,37,5]
private def accepted : List ℕ:=[111889,111953,112097,112129,112241,112289,112337]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6993+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6993 {b : ℕ} (lo : 111889≤b) (hi : b<112401) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6993,by omega⟩
  have eq : 16*(6993+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic111889
  · exact viaConic111953
  · exact viaConic112097
  · exact viaConic112129
  · exact viaConic112241
  · exact viaConic112289
  · exact viaConic112337
#print axioms conicRange6993
end PrimeQuartic191889.AllSmall
