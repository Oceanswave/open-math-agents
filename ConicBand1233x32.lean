import WiderConicSearch
import ConicValue20113
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve19777a0 : Chart := ⟨19777,933057,2620072,5924144298483534319,209749108578621264,5117980070577882865551,245265589987154124,8683826097548623,-39870722,-8448190231223553399251661365,9077635,1923456197497828636296474767,794891,48,48⟩
private def box19777a0 := curve19777a0.asBox
private theorem pass19777a0 : window curve19777a0 box19777a0 qs29 0 49=true := by decide +kernel
private theorem no19777a0 {u v:ℤ} : ¬ Parameters curve19777a0 u v := by
  apply misses (b:=box19777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤48 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19777a0
private def shape19777o0 : Shape 19777:=primeShape curve19777a0 (by
  constructor
  · change Nat.Prime 19777;norm_num
  · decide +kernel) no19777a0
theorem viaConic19777 : PowerfulEuclid.Cube.Primitive.SquareGoal 19777:=squareGoal (by decide +kernel) (clearNorm 19777 19777 (by norm_num) (by decide) (by decide) [shape19777o0] (by decide +kernel))
private def curve19793a0 : Chart := ⟨19793,2150489,1769056,1081736887047122657,420859183992929,1585810094958282109576,325983962741309069,126826907907886,23917381,11429820116731469697917117093,-10334027,-4938503496325377749677413752,794409,42,39⟩
private def box19793a0 := curve19793a0.asBox
private theorem pass19793a0 : window curve19793a0 box19793a0 qs29 0 40=true := by decide +kernel
private theorem no19793a0 {u v:ℤ} : ¬ Parameters curve19793a0 u v := by
  apply misses (b:=box19793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤39 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19793a0
private def shape19793o0 : Shape 19793:=primeShape curve19793a0 (by
  constructor
  · change Nat.Prime 19793;norm_num
  · decide +kernel) no19793a0
theorem viaConic19793 : PowerfulEuclid.Cube.Primitive.SquareGoal 19793:=squareGoal (by decide +kernel) (clearNorm 19793 19793 (by norm_num) (by decide) (by decide) [shape19793o0] (by decide +kernel))
private def curve19841a0 : Chart := ⟨19841,1690936,2225185,6511386042051887,13751131226742,8443562874722570530,-2785326086695505,-5882216824507,-1452061,5244610079392095447307366,-922224,3330924310932733426348885,792968,51,35⟩
private def box19841a0 := curve19841a0.asBox
private theorem pass19841a0 : window curve19841a0 box19841a0 qs29 0 36=true := by decide +kernel
private theorem no19841a0 {u v:ℤ} : ¬ Parameters curve19841a0 u v := by
  apply misses (b:=box19841a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤35 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19841a0
private def shape19841o0 : Shape 19841:=primeShape curve19841a0 (by
  constructor
  · change Nat.Prime 19841;norm_num
  · decide +kernel) no19841a0
theorem viaConic19841 : PowerfulEuclid.Cube.Primitive.SquareGoal 19841:=squareGoal (by decide +kernel) (clearNorm 19841 19841 (by norm_num) (by decide) (by decide) [shape19841o0] (by decide +kernel))
private def curve19889a0 : Chart := ⟨19889,2622620,994687,90211418710839,1367086262476,145233947143726958,9176285681840,139059714119,107570,1589149378358609373227,-205957,-3042636780873887800332,791532,50,25⟩
private def box19889a0 := curve19889a0.asBox
private theorem pass19889a0 : window curve19889a0 box19889a0 qs29 0 26=true := by decide +kernel
private theorem no19889a0 {u v:ℤ} : ¬ Parameters curve19889a0 u v := by
  apply misses (b:=box19889a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19889a0
private def shape19889o0 : Shape 19889:=primeShape curve19889a0 (by
  constructor
  · change Nat.Prime 19889;norm_num
  · decide +kernel) no19889a0
theorem viaConic19889 : PowerfulEuclid.Cube.Primitive.SquareGoal 19889:=squareGoal (by decide +kernel) (clearNorm 19889 19889 (by norm_num) (by decide) (by decide) [shape19889o0] (by decide +kernel))
private def curve19937a0 : Chart := ⟨19937,376873,2789732,431291833,27,264769859816,-79868858,-5,119,-5834743209762,-270,13238492996939,790102,55,52⟩
private def box19937a0 := curve19937a0.asBox
private theorem pass19937a0 : window curve19937a0 box19937a0 qs29 0 53=true := by decide +kernel
private theorem no19937a0 {u v:ℤ} : ¬ Parameters curve19937a0 u v := by
  apply misses (b:=box19937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤52 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19937a0
private def shape19937o0 : Shape 19937:=primeShape curve19937a0 (by
  constructor
  · change Nat.Prime 19937;norm_num
  · decide +kernel) no19937a0
theorem viaConic19937 : PowerfulEuclid.Cube.Primitive.SquareGoal 19937:=squareGoal (by decide +kernel) (clearNorm 19937 19937 (by norm_num) (by decide) (by decide) [shape19937o0] (by decide +kernel))
private def curve20129a0 : Chart := ⟨20129,2521820,1340233,5953633881472872883,13387634296823668,9443183714714435702114,-1967541597004806373,-4424310914794161,-45662889,142502873719049334903080777591,18150901,-56644588411608522884779887428,784443,38,37⟩
private def box20129a0 := curve20129a0.asBox
private theorem pass20129a0 : window curve20129a0 box20129a0 qs29 0 38=true := by decide +kernel
private theorem no20129a0 {u v:ℤ} : ¬ Parameters curve20129a0 u v := by
  apply misses (b:=box20129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤37 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20129a0
private def shape20129o0 : Shape 20129:=primeShape curve20129a0 (by
  constructor
  · change Nat.Prime 20129;norm_num
  · decide +kernel) no20129a0
theorem viaConic20129 : PowerfulEuclid.Cube.Primitive.SquareGoal 20129:=squareGoal (by decide +kernel) (clearNorm 20129 20129 (by norm_num) (by decide) (by decide) [shape20129o0] (by decide +kernel))
private def curve20161a0 : Chart := ⟨20161,1676295,2320516,36344868376856,310438099935,46494896915415915,-12524101021751,-106974059839,6145,-98453381716767330064,164319,-2632670664006101042927,783509,54,32⟩
private def box20161a0 := curve20161a0.asBox
private theorem pass20161a0 : window curve20161a0 box20161a0 qs29 0 33=true := by decide +kernel
private theorem no20161a0 {u v:ℤ} : ¬ Parameters curve20161a0 u v := by
  apply misses (b:=box20161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤32 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20161a0
private def shape20161o0 : Shape 20161:=primeShape curve20161a0 (by
  constructor
  · change Nat.Prime 20161;norm_num
  · decide +kernel) no20161a0
theorem viaConic20161 : PowerfulEuclid.Cube.Primitive.SquareGoal 20161:=squareGoal (by decide +kernel) (clearNorm 20161 20161 (by norm_num) (by decide) (by decide) [shape20161o0] (by decide +kernel))
private def curve20177a0 : Chart := ⟨20177,2206087,1829608,547309484911347988,16132409653140027,792430011658096635967,1403171874116189,41359676948908,7842713,15933278013553459037283651,-14904054,-30279118451869077113807881,783043,61,25⟩
private def box20177a0 := curve20177a0.asBox
private theorem pass20177a0 : window curve20177a0 box20177a0 qs29 0 26=true := by decide +kernel
private theorem no20177a0 {u v:ℤ} : ¬ Parameters curve20177a0 u v := by
  apply misses (b:=box20177a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20177a0
private def shape20177o0 : Shape 20177:=primeShape curve20177a0 (by
  constructor
  · change Nat.Prime 20177;norm_num
  · decide +kernel) no20177a0
theorem viaConic20177 : PowerfulEuclid.Cube.Primitive.SquareGoal 20177:=squareGoal (by decide +kernel) (clearNorm 20177 20177 (by norm_num) (by decide) (by decide) [shape20177o0] (by decide +kernel))
private def ws : Array ℕ:=#[109,5,3,0,0,3,5,0,3,7,0,3,11,0,3,19,5,3,37,13,3,5,43,3,0,0,3,0,0,3,7,5]
private def accepted : List ℕ:=[19777,19793,19841,19889,19937,20113,20129,20161,20177]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1233+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1233 {b : ℕ} (lo : 19729≤b) (hi : b<20241) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1233,by omega⟩
  have eq : 16*(1233+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic19777
  · exact viaConic19793
  · exact viaConic19841
  · exact viaConic19889
  · exact viaConic19937
  · exact conicValue20113
  · exact viaConic20129
  · exact viaConic20161
  · exact viaConic20177
#print axioms conicRange1233
end PrimeQuartic191889.AllSmall
