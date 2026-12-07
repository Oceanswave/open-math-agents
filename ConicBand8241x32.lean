import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve131969a0 : Chart := ⟨131969,45819772,14103065,262680836495111974969,16862571480456126,1778059420286303294999020,-55620566725645420372,-3570514677465359,-50529001,19023656757008287345845225697596,-330169254,124305377812901654335009674306383,191458,27,2⟩
private def box131969a0 := curve131969a0.asBox
private theorem pass131969a0 : window curve131969a0 box131969a0 qs29 0 3=true := by decide +kernel
private theorem no131969a0 {u v:ℤ} : ¬ Parameters curve131969a0 u v := by
  apply misses (b:=box131969a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131969a0
private def shape131969o0 : Shape 131969:=primeShape curve131969a0 (by
  constructor
  · change Nat.Prime 131969;norm_num
  · decide +kernel) no131969a0
theorem viaConic131969 : PowerfulEuclid.Cube.Primitive.SquareGoal 131969:=squareGoal (by decide +kernel) (clearNorm 131969 131969 (by norm_num) (by decide) (by decide) [shape131969o0] (by decide +kernel))
private def curve132001a0 : Chart := ⟨132001,44062920,18933551,22644590298744483,7833769211113780,114774048989455628520,1706390121327563,590316107213727,-1486806,-12859138342542832477017229,-190813,-1650309969529061285357396,191423,10,10⟩
private def box132001a0 := curve132001a0.asBox
private theorem pass132001a0 : window curve132001a0 box132001a0 qs29 0 11=true := by decide +kernel
private theorem no132001a0 {u v:ℤ} : ¬ Parameters curve132001a0 u v := by
  apply misses (b:=box132001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132001a0
private def shape132001o0 : Shape 132001:=primeShape curve132001a0 (by
  constructor
  · change Nat.Prime 132001;norm_num
  · decide +kernel) no132001a0
theorem viaConic132001 : PowerfulEuclid.Cube.Primitive.SquareGoal 132001:=squareGoal (by decide +kernel) (clearNorm 132001 132001 (by norm_num) (by decide) (by decide) [shape132001o0] (by decide +kernel))
private def shape132017o0 : Shape 132017:=badShape 132017 97 8021648 47291753 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape132017o1 : Shape 132017:=badShape 132017 97 21476392 42890807 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic132017 : PowerfulEuclid.Cube.Primitive.SquareGoal 132017:=squareGoal (by decide +kernel) (clearNorm 132017 97 (by norm_num) (by decide) (by decide) [shape132017o0,shape132017o1] (by decide +kernel))
private def curve132049a0 : Chart := ⟨132049,40625640,25536007,569167237932019051,475036295093316,3625867198406174662776,210743747012299002,175890181519483,-4950227,-6645869545860682163114983684,-5775223,-7753458307316849595808718553,191371,15,5⟩
private def box132049a0 := curve132049a0.asBox
private theorem pass132049a0 : window curve132049a0 box132049a0 qs29 0 6=true := by decide +kernel
private theorem no132049a0 {u v:ℤ} : ¬ Parameters curve132049a0 u v := by
  apply misses (b:=box132049a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132049a0
private def shape132049o0 : Shape 132049:=primeShape curve132049a0 (by
  constructor
  · change Nat.Prime 132049;norm_num
  · decide +kernel) no132049a0
theorem viaConic132049 : PowerfulEuclid.Cube.Primitive.SquareGoal 132049:=squareGoal (by decide +kernel) (clearNorm 132049 132049 (by norm_num) (by decide) (by decide) [shape132049o0] (by decide +kernel))
private def curve132113a0 : Chart := ⟨132113,47737199,5199964,16998412797008955,426341072427457,117087266268207005312,-4245583839805888,-106484457634893,-319341,9338849941625720333470846,-2209931,64627511000300211254638647,191301,11,5⟩
private def box132113a0 := curve132113a0.asBox
private theorem pass132113a0 : window curve132113a0 box132113a0 qs29 0 6=true := by decide +kernel
private theorem no132113a0 {u v:ℤ} : ¬ Parameters curve132113a0 u v := by
  apply misses (b:=box132113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132113a0
private def shape132113o0 : Shape 132113:=primeShape curve132113a0 (by
  constructor
  · change Nat.Prime 132113;norm_num
  · decide +kernel) no132113a0
theorem viaConic132113 : PowerfulEuclid.Cube.Primitive.SquareGoal 132113:=squareGoal (by decide +kernel) (clearNorm 132113 132113 (by norm_num) (by decide) (by decide) [shape132113o0] (by decide +kernel))
private def curve132241a0 : Chart := ⟨132241,22330180,42590511,79324785276601653637,1711491295401391680,359000010394294343595770,25544236006752397166,551135908162756813,-49566349,-5730142264166477199065073926220,-91693438,-10600265200701558606442588983491,191162,11,10⟩
private def box132241a0 := curve132241a0.asBox
private theorem pass132241a0 : window curve132241a0 box132241a0 qs29 0 11=true := by decide +kernel
private theorem no132241a0 {u v:ℤ} : ¬ Parameters curve132241a0 u v := by
  apply misses (b:=box132241a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132241a0
private def shape132241o0 : Shape 132241:=primeShape curve132241a0 (by
  constructor
  · change Nat.Prime 132241;norm_num
  · decide +kernel) no132241a0
theorem viaConic132241 : PowerfulEuclid.Cube.Primitive.SquareGoal 132241:=squareGoal (by decide +kernel) (clearNorm 132241 132241 (by norm_num) (by decide) (by decide) [shape132241o0] (by decide +kernel))
private def curve132257a0 : Chart := ⟨132257,44949193,17117188,6363397634221,71593978896,42476971177267303,-1061232167545,-11939821739,3762,-26649782963558361593,96067,-680532881435449527686,191145,32,2⟩
private def box132257a0 := curve132257a0.asBox
private theorem pass132257a0 : window curve132257a0 box132257a0 qs29 0 3=true := by decide +kernel
private theorem no132257a0 {u v:ℤ} : ¬ Parameters curve132257a0 u v := by
  apply misses (b:=box132257a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132257a0
private def shape132257o0 : Shape 132257:=primeShape curve132257a0 (by
  constructor
  · change Nat.Prime 132257;norm_num
  · decide +kernel) no132257a0
theorem viaConic132257 : PowerfulEuclid.Cube.Primitive.SquareGoal 132257:=squareGoal (by decide +kernel) (clearNorm 132257 132257 (by norm_num) (by decide) (by decide) [shape132257o0] (by decide +kernel))
private def ws : Array ℕ:=#[11,7,3,5,29,3,127,0,3,0,0,3,0,5,3,7,0,3,5,283,3,163,7,3,0,0,3,263,5,3,59,13]
private def accepted : List ℕ:=[131969,132001,132017,132049,132113,132241,132257]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8241+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8241 {b : ℕ} (lo : 131857≤b) (hi : b<132369) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8241,by omega⟩
  have eq : 16*(8241+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic131969
  · exact viaConic132001
  · exact viaConic132017
  · exact viaConic132049
  · exact viaConic132113
  · exact viaConic132241
  · exact viaConic132257
#print axioms conicRange8241
end PrimeQuartic191889.AllSmall
