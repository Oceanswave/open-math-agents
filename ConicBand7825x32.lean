import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve125201a0 : Chart := ⟨125201,42944249,10879040,2604218756493820910904955,64808467966183350272,17065822747839094818690070903,567369418208898826668277,14119529195960903859,4946454957,18391186561275589449998098346745131965,39364251683,146358412810886049807792616920146671928,199169,21,3⟩
private def box125201a0 := curve125201a0.asBox
private theorem pass125201a0 : window curve125201a0 box125201a0 qs29 0 4=true := by decide +kernel
private theorem no125201a0 {u v:ℤ} : ¬ Parameters curve125201a0 u v := by
  apply misses (b:=box125201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass125201a0
private def shape125201o0 : Shape 125201:=primeShape curve125201a0 (by
  constructor
  · change Nat.Prime 125201;norm_num
  · decide +kernel) no125201a0
theorem viaConic125201 : PowerfulEuclid.Cube.Primitive.SquareGoal 125201:=squareGoal (by decide +kernel) (clearNorm 125201 125201 (by norm_num) (by decide) (by decide) [shape125201o0] (by decide +kernel))
private def curve125329a0 : Chart := ⟨125329,37733292,23340655,890716407579723868776,134723905018380065761,4863126996717668519892870,-51803136775613681473,-7835401727442929652,18359939,-5192822171564112604219371468527,778792177,-220269211339225187519040433170602,199016,24,4⟩
private def box125329a0 := curve125329a0.asBox
private theorem pass125329a0 : window curve125329a0 box125329a0 qs29 0 5=true := by decide +kernel
private theorem no125329a0 {u v:ℤ} : ¬ Parameters curve125329a0 u v := by
  apply misses (b:=box125329a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass125329a0
private def shape125329o0 : Shape 125329:=primeShape curve125329a0 (by
  constructor
  · change Nat.Prime 125329;norm_num
  · decide +kernel) no125329a0
theorem viaConic125329 : PowerfulEuclid.Cube.Primitive.SquareGoal 125329:=squareGoal (by decide +kernel) (clearNorm 125329 125329 (by norm_num) (by decide) (by decide) [shape125329o0] (by decide +kernel))
private def curve125441a0 : Chart := ⟨125441,43641164,8325785,607811215,43641164,3949397535734,134560006,9661479,-14,-12240697772361,473,413560717594768,198883,13,5⟩
private def box125441a0 := curve125441a0.asBox
private theorem pass125441a0 : window curve125441a0 box125441a0 qs29 0 6=true := by decide +kernel
private theorem no125441a0 {u v:ℤ} : ¬ Parameters curve125441a0 u v := by
  apply misses (b:=box125441a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass125441a0
private def shape125441o0 : Shape 125441:=primeShape curve125441a0 (by
  constructor
  · change Nat.Prime 125441;norm_num
  · decide +kernel) no125441a0
theorem viaConic125441 : PowerfulEuclid.Cube.Primitive.SquareGoal 125441:=squareGoal (by decide +kernel) (clearNorm 125441 125441 (by norm_num) (by decide) (by decide) [shape125441o0] (by decide +kernel))
private def curve125617a0 : Chart := ⟨125617,41089032,17142967,13504620687187546267,6328510276380875082,54016369270762715236422,2569224560505452150,1203985244022062503,19704759,202495880147084747147760086293,-32392600,-332882429429989850698429418561,198674,14,10⟩
private def box125617a0 := curve125617a0.asBox
private theorem pass125617a0 : window curve125617a0 box125617a0 qs29 0 11=true := by decide +kernel
private theorem no125617a0 {u v:ℤ} : ¬ Parameters curve125617a0 u v := by
  apply misses (b:=box125617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass125617a0
private def shape125617o0 : Shape 125617:=primeShape curve125617a0 (by
  constructor
  · change Nat.Prime 125617;norm_num
  · decide +kernel) no125617a0
theorem viaConic125617 : PowerfulEuclid.Cube.Primitive.SquareGoal 125617:=squareGoal (by decide +kernel) (clearNorm 125617 125617 (by norm_num) (by decide) (by decide) [shape125617o0] (by decide +kernel))
private def curve125633a0 : Chart := ⟨125633,42902561,11929696,3062842989900927720879406082188689452128607913,1243208543685567383165698127957731579835220520,15662367902509629894501564147599939245226696856167,1474991370006120669267839441996671133661256934,598699273550879489773737714159852253316963337,-152297530908582591828,-1148722238371181077641684199964373490816443192172375505806532291495749,-669608214468042467183,-5050599588624797503329963461574326821974580073055755400108338677682831,198655,14,8⟩
private def box125633a0 := curve125633a0.asBox
private theorem pass125633a0 : window curve125633a0 box125633a0 qs29 0 9=true := by decide +kernel
private theorem no125633a0 {u v:ℤ} : ¬ Parameters curve125633a0 u v := by
  apply misses (b:=box125633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass125633a0
private def curve125633a1 : Chart := ⟨125633,42902561,11929696,573331762659510396805120900895481406819255340075295644926898267929,232715469926082880338752162329807767885793084421936734862120212480,2931829358075610397446290843602937925676607208339642193571036683971031,99154700441343471737452161064926579219475683196109376165951041057,40246911494228305163347702668518107186731050216933005915535220009,2098181084837788378481331879049,1063870977108279444497462633542314554360673894184463991429321020634044859653306202864247307236911768,9288670099825031885960301645177,4709768192339459287213245479241268542042287340369556549510976583116867908088143669796583343312469713,198655,12,9⟩
private def box125633a1 := curve125633a1.asBox
private theorem pass125633a1 : window curve125633a1 box125633a1 qs29 0 10=true := by decide +kernel
private theorem no125633a1 {u v:ℤ} : ¬ Parameters curve125633a1 u v := by
  apply misses (b:=box125633a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass125633a1
private def shape125633o0 : Shape 125633:=doubleShape curve125633a0 curve125633a1 73 1721 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no125633a0 no125633a1
private def shape125633o1 : Shape 125633:=badShape 125633 73 13610401 42399344 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic125633 : PowerfulEuclid.Cube.Primitive.SquareGoal 125633:=squareGoal (by decide +kernel) (clearNorm 125633 73 (by norm_num) (by decide) (by decide) [shape125633o0,shape125633o1] (by decide +kernel))
private def shape125681o0 : Shape 125681:=badShape 125681 17 24072095 37493404 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape125681o1 : Shape 125681:=badShape 125681 17 27727180 34877279 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic125681 : PowerfulEuclid.Cube.Primitive.SquareGoal 125681:=squareGoal (by decide +kernel) (clearNorm 125681 17 (by norm_num) (by decide) (by decide) [shape125681o0,shape125681o1] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,61,251,3,13,107,3,0,5,3,7,37,3,5,0,3,271,7,3,11,47,3,199,5,3,0,0,3,5,0,3]
private def accepted : List ℕ:=[125201,125329,125441,125617,125633,125681]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7825+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7825 {b : ℕ} (lo : 125201≤b) (hi : b<125713) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7825,by omega⟩
  have eq : 16*(7825+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic125201
  · exact viaConic125329
  · exact viaConic125441
  · exact viaConic125617
  · exact viaConic125633
  · exact viaConic125681
#print axioms conicRange7825
end PrimeQuartic191889.AllSmall
