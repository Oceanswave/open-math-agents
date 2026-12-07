import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape148801o0 : Shape 148801:=badShape 148801 17 10658376 56401345 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape148801o1 : Shape 148801:=badShape 148801 17 16286751 55040480 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic148801 : PowerfulEuclid.Cube.Primitive.SquareGoal 148801:=squareGoal (by decide +kernel) (clearNorm 148801 17 (by norm_num) (by decide) (by decide) [shape148801o0,shape148801o1] (by decide +kernel))
private def curve148817a0 : Chart := ⟨148817,50655512,27014713,1475478,372467,8576627158,-670271,-169202,5,-19480685113,12,-46753644271,174960,20,4⟩
private def box148817a0 := curve148817a0.asBox
private theorem pass148817a0 : window curve148817a0 box148817a0 qs29 0 5=true := by decide +kernel
private theorem no148817a0 {u v:ℤ} : ¬ Parameters curve148817a0 u v := by
  apply misses (b:=box148817a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass148817a0
private def shape148817o0 : Shape 148817:=primeShape curve148817a0 (by
  constructor
  · change Nat.Prime 148817;norm_num
  · decide +kernel) no148817a0
theorem viaConic148817 : PowerfulEuclid.Cube.Primitive.SquareGoal 148817:=squareGoal (by decide +kernel) (clearNorm 148817 148817 (by norm_num) (by decide) (by decide) [shape148817o0] (by decide +kernel))
private def curve148913a0 : Chart := ⟨148913,57408244,2539969,506931898196690946715546,6234536341656696112875,3838551959101067035399266952,37939104253161556646105,466596647552966799106,1383839766,397549016380153319902951685631805097,10752540337,3088986123673997888640636827253978215,174875,9,5⟩
private def box148913a0 := curve148913a0.asBox
private theorem pass148913a0 : window curve148913a0 box148913a0 qs29 0 6=true := by decide +kernel
private theorem no148913a0 {u v:ℤ} : ¬ Parameters curve148913a0 u v := by
  apply misses (b:=box148913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass148913a0
private def shape148913o0 : Shape 148913:=primeShape curve148913a0 (by
  constructor
  · change Nat.Prime 148913;norm_num
  · decide +kernel) no148913a0
theorem viaConic148913 : PowerfulEuclid.Cube.Primitive.SquareGoal 148913:=squareGoal (by decide +kernel) (clearNorm 148913 148913 (by norm_num) (by decide) (by decide) [shape148913o0] (by decide +kernel))
private def curve148961a0 : Chart := ⟨148961,56767025,9102584,219638033233047,3158415575,1654834673406388180,60039221924179,863369658,-95299,-43109249754816077238541,172474,78019966024954596644667,174833,11,4⟩
private def box148961a0 := curve148961a0.asBox
private theorem pass148961a0 : window curve148961a0 box148961a0 qs29 0 5=true := by decide +kernel
private theorem no148961a0 {u v:ℤ} : ¬ Parameters curve148961a0 u v := by
  apply misses (b:=box148961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass148961a0
private def shape148961o0 : Shape 148961:=primeShape curve148961a0 (by
  constructor
  · change Nat.Prime 148961;norm_num
  · decide +kernel) no148961a0
theorem viaConic148961 : PowerfulEuclid.Cube.Primitive.SquareGoal 148961:=squareGoal (by decide +kernel) (clearNorm 148961 148961 (by norm_num) (by decide) (by decide) [shape148961o0] (by decide +kernel))
private def curve149057a0 : Chart := ⟨149057,47366912,32682143,546619513,47366912,3514858744528,-87432223,-7576375,16,-8995270933625,423,-237812475307711,174748,15,5⟩
private def box149057a0 := curve149057a0.asBox
private theorem pass149057a0 : window curve149057a0 box149057a0 qs29 0 6=true := by decide +kernel
private theorem no149057a0 {u v:ℤ} : ¬ Parameters curve149057a0 u v := by
  apply misses (b:=box149057a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149057a0
private def shape149057o0 : Shape 149057:=primeShape curve149057a0 (by
  constructor
  · change Nat.Prime 149057;norm_num
  · decide +kernel) no149057a0
theorem viaConic149057 : PowerfulEuclid.Cube.Primitive.SquareGoal 149057:=squareGoal (by decide +kernel) (clearNorm 149057 149057 (by norm_num) (by decide) (by decide) [shape149057o0] (by decide +kernel))
private def curve149153a0 : Chart := ⟨149153,53660599,20944924,7792940877031109555273,181982115499733578125,56547502258743653349375136,3789793975993195597879,88499930378290623212,773549153,21272354473567030605997529418128620,612364719,16839834054700681217998925036411443,174664,10,6⟩
private def box149153a0 := curve149153a0.asBox
private theorem pass149153a0 : window curve149153a0 box149153a0 qs29 0 7=true := by decide +kernel
private theorem no149153a0 {u v:ℤ} : ¬ Parameters curve149153a0 u v := by
  apply misses (b:=box149153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149153a0
private def shape149153o0 : Shape 149153:=primeShape curve149153a0 (by
  constructor
  · change Nat.Prime 149153;norm_num
  · decide +kernel) no149153a0
theorem viaConic149153 : PowerfulEuclid.Cube.Primitive.SquareGoal 149153:=squareGoal (by decide +kernel) (clearNorm 149153 149153 (by norm_num) (by decide) (by decide) [shape149153o0] (by decide +kernel))
private def curve149249a0 : Chart := ⟨149249,14196832,55883905,4659891530096041,356648618340144,10987298742790401200,1593124701852380,121931105067481,-62476,-234681098960974572054405,-1499655,-5633214089607534442894051,174580,61,2⟩
private def box149249a0 := curve149249a0.asBox
private theorem pass149249a0 : window curve149249a0 box149249a0 qs29 0 3=true := by decide +kernel
private theorem no149249a0 {u v:ℤ} : ¬ Parameters curve149249a0 u v := by
  apply misses (b:=box149249a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass149249a0
private def shape149249o0 : Shape 149249:=primeShape curve149249a0 (by
  constructor
  · change Nat.Prime 149249;norm_num
  · decide +kernel) no149249a0
theorem viaConic149249 : PowerfulEuclid.Cube.Primitive.SquareGoal 149249:=squareGoal (by decide +kernel) (clearNorm 149249 149249 (by norm_num) (by decide) (by decide) [shape149249o0] (by decide +kernel))
private def ws : Array ℕ:=#[11,31,3,0,0,3,47,5,3,7,0,3,5,0,3,13,7,3,103,0,3,29,5,3,293,0,3,5,13,3,7,0]
private def accepted : List ℕ:=[148801,148817,148913,148961,149057,149153,149249]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(9297+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange9297 {b : ℕ} (lo : 148753≤b) (hi : b<149265) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-9297,by omega⟩
  have eq : 16*(9297+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic148801
  · exact viaConic148817
  · exact viaConic148913
  · exact viaConic148961
  · exact viaConic149057
  · exact viaConic149153
  · exact viaConic149249
#print axioms conicRange9297
end PrimeQuartic191889.AllSmall
