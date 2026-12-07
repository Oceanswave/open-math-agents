import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve109441a0 : Chart := ⟨109441,24217840,26912961,693701727909685425055229,4169482286832511582968,3390878003612283923734604264,317148790441466095116246,1906217342171891280101,1090157677,1690019694703967235390853123657412230,-12427951769,-19266463647937975796499199890124987923,220314,15,8⟩
private def box109441a0 := curve109441a0.asBox
private theorem pass109441a0 : window curve109441a0 box109441a0 qs29 0 9=true := by decide +kernel
private theorem no109441a0 {u v:ℤ} : ¬ Parameters curve109441a0 u v := by
  apply misses (b:=box109441a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass109441a0
private def shape109441o0 : Shape 109441:=primeShape curve109441a0 (by
  constructor
  · change Nat.Prime 109441;norm_num
  · decide +kernel) no109441a0
theorem viaConic109441 : PowerfulEuclid.Cube.Primitive.SquareGoal 109441:=squareGoal (by decide +kernel) (clearNorm 109441 109441 (by norm_num) (by decide) (by decide) [shape109441o0] (by decide +kernel))
private def curve109537a0 : Chart := ⟨109537,34332137,11643372,5092364265523742153678769,45576747770122941473549,29746107784600742941294737184,765303258505717852891645,6849477327596661466874,-12758173647,-57033858878999438317401341298240430072,-15257317786,-68205977873909098716948776915318625953,220169,21,4⟩
private def box109537a0 := curve109537a0.asBox
private theorem pass109537a0 : window curve109537a0 box109537a0 qs29 0 5=true := by decide +kernel
private theorem no109537a0 {u v:ℤ} : ¬ Parameters curve109537a0 u v := by
  apply misses (b:=box109537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass109537a0
private def shape109537o0 : Shape 109537:=primeShape curve109537a0 (by
  constructor
  · change Nat.Prime 109537;norm_num
  · decide +kernel) no109537a0
theorem viaConic109537 : PowerfulEuclid.Cube.Primitive.SquareGoal 109537:=squareGoal (by decide +kernel) (clearNorm 109537 109537 (by norm_num) (by decide) (by decide) [shape109537o0] (by decide +kernel))
private def curve109633a0 : Chart := ⟨109633,32313159,16540316,2530668089577698929685633580490223691553998850859,680353480023361544829079198668749511654955617903,11620192209950344458577367063433382560918023709229428,-871018876851803679697972542101463617896914203679,-234167699222482271198423134937458052544691956304,-3168404075548791831909,12672031778701888948322258185565275238473208479045689011016861739922720918,-39650062651087598729405,158580421550264316614459943834532447103800435864901502103681933925780339321,220025,28,4⟩
private def box109633a0 := curve109633a0.asBox
private theorem pass109633a0 : window curve109633a0 box109633a0 qs29 0 5=true := by decide +kernel
private theorem no109633a0 {u v:ℤ} : ¬ Parameters curve109633a0 u v := by
  apply misses (b:=box109633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass109633a0
private def curve109633a1 : Chart := ⟨109633,32313159,16540316,681041887834707556937416042002527072942951662995112078524328466845,183093634524141938437336019272331581698734540151185380542370222239,3127173284003798897492817703724741671856269095915631519245755927778276,-176950859513735885168045447499356910531217293429296247422675865239,-47572075344070535644475841410613821680722051218491249082942011496,-1463271626203870771486474134149,1188928535991685597018192701300966330569795216115818579469355964620354454044230955722847711134150781,10187145314007239907960218855604,-8277197170520211695061881387470307017622445836460809898857486986320719271042266873516470126455040327,220025,13,10⟩
private def box109633a1 := curve109633a1.asBox
private theorem pass109633a1 : window curve109633a1 box109633a1 qs29 0 11=true := by decide +kernel
private theorem no109633a1 {u v:ℤ} : ¬ Parameters curve109633a1 u v := by
  apply misses (b:=box109633a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass109633a1
private def shape109633o0 : Shape 109633:=doubleShape curve109633a0 curve109633a1 17 6449 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no109633a0 no109633a1
private def shape109633o1 : Shape 109633:=badShape 109633 17 19711801 30482244 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic109633 : PowerfulEuclid.Cube.Primitive.SquareGoal 109633:=squareGoal (by decide +kernel) (clearNorm 109633 17 (by norm_num) (by decide) (by decide) [shape109633o0,shape109633o1] (by decide +kernel))
private def curve109793a0 : Chart := ⟨109793,33113896,15065521,775070132536461436532,51273828110838791375,4313715903618453954096248,-54592460018182879967,-3611498229146983332,-19402460,5895219763227006681720377415309,-921462569,279976062202562422863813367622467,219784,28,3⟩
private def box109793a0 := curve109793a0.asBox
private theorem pass109793a0 : window curve109793a0 box109793a0 qs29 0 4=true := by decide +kernel
private theorem no109793a0 {u v:ℤ} : ¬ Parameters curve109793a0 u v := by
  apply misses (b:=box109793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass109793a0
private def shape109793o0 : Shape 109793:=primeShape curve109793a0 (by
  constructor
  · change Nat.Prime 109793;norm_num
  · decide +kernel) no109793a0
theorem viaConic109793 : PowerfulEuclid.Cube.Primitive.SquareGoal 109793:=squareGoal (by decide +kernel) (clearNorm 109793 109793 (by norm_num) (by decide) (by decide) [shape109793o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,7,3,139,37,3,0,23,3,103,5,3,0,71,3,5,127,3,0,19,3,11,7,3,197,5,3,151,0,3,5]
private def accepted : List ℕ:=[109441,109537,109633,109793]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6833+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6833 {b : ℕ} (lo : 109329≤b) (hi : b<109841) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6833,by omega⟩
  have eq : 16*(6833+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact viaConic109441
  · exact viaConic109537
  · exact viaConic109633
  · exact viaConic109793
#print axioms conicRange6833
end PrimeQuartic191889.AllSmall
