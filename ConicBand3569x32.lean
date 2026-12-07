import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve57137a0 : Chart := ⟨57137,13640447,685388,201547897531192317534820871778392567466204,56768941567722589175328812677075144300841,703173500517626646531121055735598318002848241,38608317556976564866646218628764736011267,10874602763250738916743080485330734256537,-292537351231795168,-39404554796093883654071967952502306369612103940265467632274073,-7954306636029765385,-1071438947486790247644008340035432158996375121798677019588989453,358707,18,14⟩
private def box57137a0 := curve57137a0.asBox
private theorem pass57137a0 : window curve57137a0 box57137a0 qs29 0 15=true := by decide +kernel
private theorem no57137a0 {u v:ℤ} : ¬ Parameters curve57137a0 u v := by
  apply misses (b:=box57137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass57137a0
private def curve57137a1 : Chart := ⟨57137,13640447,685388,100079973222848452425864804012078695520655746714470319708573,28189002314668281650597565330581341046353815399025304899009,349165562962410995454802381753330248500873805905088151413651968,-45540703860796147054256132938122446187053391729222490105216,-12827211730813327225713075453988201825493273208211688959691,2185766688622070577347246186,-347286391123046855858051147487281189051998080787671721074400271384353453621197198626038261,5886879266584458303789128135,-935339103716525516614370152792231636259372408741859789528228203521301058333829637532993426,358707,30,8⟩
private def box57137a1 := curve57137a1.asBox
private theorem pass57137a1 : window curve57137a1 box57137a1 qs29 0 9=true := by decide +kernel
private theorem no57137a1 {u v:ℤ} : ¬ Parameters curve57137a1 u v := by
  apply misses (b:=box57137a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass57137a1
private def shape57137o0 : Shape 57137:=doubleShape curve57137a0 curve57137a1 17 3361 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no57137a0 no57137a1
private def shape57137o1 : Shape 57137:=badShape 57137 17 692417 13640092 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic57137 : PowerfulEuclid.Cube.Primitive.SquareGoal 57137:=squareGoal (by decide +kernel) (clearNorm 57137 17 (by norm_num) (by decide) (by decide) [shape57137o0,shape57137o1] (by decide +kernel))
private def curve57329a0 : Chart := ⟨57329,6491095,12094792,30577953801786479,1489652011635345,70377516718339665460,5245828286489091,255558586762124,-547075,-6605207388849283363672579,4536469,54771865938099382445764074,357805,63,6⟩
private def box57329a0 := curve57329a0.asBox
private theorem pass57329a0 : window curve57329a0 box57329a0 qs29 0 7=true := by decide +kernel
private theorem no57329a0 {u v:ℤ} : ¬ Parameters curve57329a0 u v := by
  apply misses (b:=box57329a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass57329a0
private def shape57329o0 : Shape 57329:=primeShape curve57329a0 (by
  constructor
  · change Nat.Prime 57329;norm_num
  · decide +kernel) no57329a0
theorem viaConic57329 : PowerfulEuclid.Cube.Primitive.SquareGoal 57329:=squareGoal (by decide +kernel) (clearNorm 57329 57329 (by norm_num) (by decide) (by decide) [shape57329o0] (by decide +kernel))
private def curve57457a0 : Chart := ⟨57457,9983168,9487863,2079,64,6370552,1007,31,0,1,1,3085687,357207,26,12⟩
private def box57457a0 := curve57457a0.asBox
private theorem pass57457a0 : window curve57457a0 box57457a0 qs29 0 13=true := by decide +kernel
private theorem no57457a0 {u v:ℤ} : ¬ Parameters curve57457a0 u v := by
  apply misses (b:=box57457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass57457a0
private def shape57457o0 : Shape 57457:=primeShape curve57457a0 (by
  constructor
  · change Nat.Prime 57457;norm_num
  · decide +kernel) no57457a0
theorem viaConic57457 : PowerfulEuclid.Cube.Primitive.SquareGoal 57457:=squareGoal (by decide +kernel) (clearNorm 57457 57457 (by norm_num) (by decide) (by decide) [shape57457o0] (by decide +kernel))
private def shape57521o0 : Shape 57521:=badShape 57521 97 3419260 13365119 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape57521o1 : Shape 57521:=badShape 57521 97 8761025 10656556 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic57521 : PowerfulEuclid.Cube.Primitive.SquareGoal 57521:=squareGoal (by decide +kernel) (clearNorm 57521 97 (by norm_num) (by decide) (by decide) [shape57521o0,shape57521o1] (by decide +kernel))
private def curve57601a0 : Chart := ⟨57601,13823280,172799,106023943087,1888848720,394043169601740,49928174676,889485583,-3593,-666718887024607822,2191,406563061917872457,356538,18,10⟩
private def box57601a0 := curve57601a0.asBox
private theorem pass57601a0 : window curve57601a0 box57601a0 qs29 0 11=true := by decide +kernel
private theorem no57601a0 {u v:ℤ} : ¬ Parameters curve57601a0 u v := by
  apply misses (b:=box57601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass57601a0
private def shape57601o0 : Shape 57601:=primeShape curve57601a0 (by
  constructor
  · change Nat.Prime 57601;norm_num
  · decide +kernel) no57601a0
theorem viaConic57601 : PowerfulEuclid.Cube.Primitive.SquareGoal 57601:=squareGoal (by decide +kernel) (clearNorm 57601 57601 (by norm_num) (by decide) (by decide) [shape57601o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,239,0,3,7,5,3,29,11,3,5,7,3,37,0,3,19,181,3,11,5,3,0,13,3,5,0,3,67,23,3,0]
private def accepted : List ℕ:=[57137,57329,57457,57521,57601]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3569+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3569 {b : ℕ} (lo : 57105≤b) (hi : b<57617) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3569,by omega⟩
  have eq : 16*(3569+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic57137
  · exact viaConic57329
  · exact viaConic57457
  · exact viaConic57521
  · exact viaConic57601
#print axioms conicRange3569
end PrimeQuartic191889.AllSmall
