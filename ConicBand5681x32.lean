import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve90977a0 : Chart := ⟨90977,10622833,25301288,33732289164401,1164425750631,100425920687546792,-6387384712349,-220490083018,26042,-495219134099998442103,52211,-992853321960487622327,253063,19,11⟩
private def box90977a0 := curve90977a0.asBox
private theorem pass90977a0 : window curve90977a0 box90977a0 qs29 0 12=true := by decide +kernel
private theorem no90977a0 {u v:ℤ} : ¬ Parameters curve90977a0 u v := by
  apply misses (b:=box90977a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90977a0
private def shape90977o0 : Shape 90977:=primeShape curve90977a0 (by
  constructor
  · change Nat.Prime 90977;norm_num
  · decide +kernel) no90977a0
theorem viaConic90977 : PowerfulEuclid.Cube.Primitive.SquareGoal 90977:=squareGoal (by decide +kernel) (clearNorm 90977 90977 (by norm_num) (by decide) (by decide) [shape90977o0] (by decide +kernel))
private def curve91009a0 : Chart := ⟨91009,27446823,683020,216813400830621093681,26658769044876117229,1123752546573512743159620,-76802974716423132028,-9443478849003942331,-86323928,34363216037640147151931939201469,156442693,-62275595905103090134690264805722,252996,22,4⟩
private def box91009a0 := curve91009a0.asBox
private theorem pass91009a0 : window curve91009a0 box91009a0 qs29 0 5=true := by decide +kernel
private theorem no91009a0 {u v:ℤ} : ¬ Parameters curve91009a0 u v := by
  apply misses (b:=box91009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass91009a0
private def shape91009o0 : Shape 91009:=primeShape curve91009a0 (by
  constructor
  · change Nat.Prime 91009;norm_num
  · decide +kernel) no91009a0
theorem viaConic91009 : PowerfulEuclid.Cube.Primitive.SquareGoal 91009:=squareGoal (by decide +kernel) (clearNorm 91009 91009 (by norm_num) (by decide) (by decide) [shape91009o0] (by decide +kernel))
private def curve91121a0 : Chart := ⟨91121,16446656,22047415,2655,64,10410232,1286,31,0,1,1,5042393,252763,21,8⟩
private def box91121a0 := curve91121a0.asBox
private theorem pass91121a0 : window curve91121a0 box91121a0 qs29 0 9=true := by decide +kernel
private theorem no91121a0 {u v:ℤ} : ¬ Parameters curve91121a0 u v := by
  apply misses (b:=box91121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass91121a0
private def shape91121o0 : Shape 91121:=primeShape curve91121a0 (by
  constructor
  · change Nat.Prime 91121;norm_num
  · decide +kernel) no91121a0
theorem viaConic91121 : PowerfulEuclid.Cube.Primitive.SquareGoal 91121:=squareGoal (by decide +kernel) (clearNorm 91121 91121 (by norm_num) (by decide) (by decide) [shape91121o0] (by decide +kernel))
private def curve91153a0 : Chart := ⟨91153,24192576,13118599,401910183,43904000,1843439722392,-182666210,-19954153,97,-81269929662174,-297,248836794945007,252697,17,8⟩
private def box91153a0 := curve91153a0.asBox
private theorem pass91153a0 : window curve91153a0 box91153a0 qs29 0 9=true := by decide +kernel
private theorem no91153a0 {u v:ℤ} : ¬ Parameters curve91153a0 u v := by
  apply misses (b:=box91153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass91153a0
private def shape91153o0 : Shape 91153:=primeShape curve91153a0 (by
  constructor
  · change Nat.Prime 91153;norm_num
  · decide +kernel) no91153a0
theorem viaConic91153 : PowerfulEuclid.Cube.Primitive.SquareGoal 91153:=squareGoal (by decide +kernel) (clearNorm 91153 91153 (by norm_num) (by decide) (by decide) [shape91153o0] (by decide +kernel))
private def curve91249a0 : Chart := ⟨91249,21186657,17632340,852135603549687,49521058041472,3720792403726549305,70357606813913,4088766055751,-228784,-70285127366815814876743,-205463,-63120642720505270351162,252497,16,10⟩
private def box91249a0 := curve91249a0.asBox
private theorem pass91249a0 : window curve91249a0 box91249a0 qs29 0 11=true := by decide +kernel
private theorem no91249a0 {u v:ℤ} : ¬ Parameters curve91249a0 u v := by
  apply misses (b:=box91249a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass91249a0
private def shape91249o0 : Shape 91249:=primeShape curve91249a0 (by
  constructor
  · change Nat.Prime 91249;norm_num
  · decide +kernel) no91249a0
theorem viaConic91249 : PowerfulEuclid.Cube.Primitive.SquareGoal 91249:=squareGoal (by decide +kernel) (clearNorm 91249 91249 (by norm_num) (by decide) (by decide) [shape91249o0] (by decide +kernel))
private def curve91297a0 : Chart := ⟨91297,25527772,10454967,2652505403833781617,1067521801884814692,9555504699464301612218,443433678725311093,178463395039673221,-4874804,-7787233308643922240628740203,19466709,31097005076404798813849267082,252398,15,14⟩
private def box91297a0 := curve91297a0.asBox
private theorem pass91297a0 : window curve91297a0 box91297a0 qs29 0 15=true := by decide +kernel
private theorem no91297a0 {u v:ℤ} : ¬ Parameters curve91297a0 u v := by
  apply misses (b:=box91297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass91297a0
private def shape91297o0 : Shape 91297:=primeShape curve91297a0 (by
  constructor
  · change Nat.Prime 91297;norm_num
  · decide +kernel) no91297a0
theorem viaConic91297 : PowerfulEuclid.Cube.Primitive.SquareGoal 91297:=squareGoal (by decide +kernel) (clearNorm 91297 91297 (by norm_num) (by decide) (by decide) [shape91297o0] (by decide +kernel))
private def curve91393a0 : Chart := ⟨91393,27158041,5081076,7419070215188039,854769905712000,37557455453799557731,-3465340805463375,-399250707653641,148013,-2596524909103684125674456,2137559,-37498227778497577483008685,252199,20,6⟩
private def box91393a0 := curve91393a0.asBox
private theorem pass91393a0 : window curve91393a0 box91393a0 qs29 0 7=true := by decide +kernel
private theorem no91393a0 {u v:ℤ} : ¬ Parameters curve91393a0 u v := by
  apply misses (b:=box91393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass91393a0
private def shape91393o0 : Shape 91393:=primeShape curve91393a0 (by
  constructor
  · change Nat.Prime 91393;norm_num
  · decide +kernel) no91393a0
theorem viaConic91393 : PowerfulEuclid.Cube.Primitive.SquareGoal 91393:=squareGoal (by decide +kernel) (clearNorm 91393 91393 (by norm_num) (by decide) (by decide) [shape91393o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,229,79,3,13,0,3,0,5,3,23,61,3,5,0,3,0,13,3,11,7,3,0,5,3,0,127,3,5,103,3,0]
private def accepted : List ℕ:=[90977,91009,91121,91153,91249,91297,91393]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5681+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5681 {b : ℕ} (lo : 90897≤b) (hi : b<91409) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5681,by omega⟩
  have eq : 16*(5681+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic90977
  · exact viaConic91009
  · exact viaConic91121
  · exact viaConic91153
  · exact viaConic91249
  · exact viaConic91297
  · exact viaConic91393
#print axioms conicRange5681
end PrimeQuartic191889.AllSmall
