import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve141601a0 : Chart := ⟨141601,52903576,6358545,4003326969907855,2007525703824828,23074911618727574804,168980422460808,84737655475855,324595,316152922821367810043031,-290044,-282500526338362590600967,181605,19,5⟩
private def box141601a0 := curve141601a0.asBox
private theorem pass141601a0 : window curve141601a0 box141601a0 qs29 0 6=true := by decide +kernel
private theorem no141601a0 {u v:ℤ} : ¬ Parameters curve141601a0 u v := by
  apply misses (b:=box141601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass141601a0
private def shape141601o0 : Shape 141601:=primeShape curve141601a0 (by
  constructor
  · change Nat.Prime 141601;norm_num
  · decide +kernel) no141601a0
theorem viaConic141601 : PowerfulEuclid.Cube.Primitive.SquareGoal 141601:=squareGoal (by decide +kernel) (clearNorm 141601 141601 (by norm_num) (by decide) (by decide) [shape141601o0] (by decide +kernel))
private def curve141649a0 : Chart := ⟨141649,51582375,13467232,2579108473,904901625,15427795809000,18000962,6315787,-407,-43825249611104,372,40056493502041,181559,10,8⟩
private def box141649a0 := curve141649a0.asBox
private theorem pass141649a0 : window curve141649a0 box141649a0 qs29 0 9=true := by decide +kernel
private theorem no141649a0 {u v:ℤ} : ¬ Parameters curve141649a0 u v := by
  apply misses (b:=box141649a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass141649a0
private def shape141649o0 : Shape 141649:=primeShape curve141649a0 (by
  constructor
  · change Nat.Prime 141649;norm_num
  · decide +kernel) no141649a0
theorem viaConic141649 : PowerfulEuclid.Cube.Primitive.SquareGoal 141649:=squareGoal (by decide +kernel) (clearNorm 141649 141649 (by norm_num) (by decide) (by decide) [shape141649o0] (by decide +kernel))
private def curve141697a0 : Chart := ⟨141697,47750552,23767263,101525566183902341761,26467763547615589364,575327786934213466391664,16485679699574092691,4297824563910074525,-74223205,-6934042368341293579334645809143,40588678,3791854756567870643622589363951,181513,10,9⟩
private def box141697a0 := curve141697a0.asBox
private theorem pass141697a0 : window curve141697a0 box141697a0 qs29 0 10=true := by decide +kernel
private theorem no141697a0 {u v:ℤ} : ¬ Parameters curve141697a0 u v := by
  apply misses (b:=box141697a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass141697a0
private def shape141697o0 : Shape 141697:=primeShape curve141697a0 (by
  constructor
  · change Nat.Prime 141697;norm_num
  · decide +kernel) no141697a0
theorem viaConic141697 : PowerfulEuclid.Cube.Primitive.SquareGoal 141697:=squareGoal (by decide +kernel) (clearNorm 141697 141697 (by norm_num) (by decide) (by decide) [shape141697o0] (by decide +kernel))
private def curve141761a0 : Chart := ⟨141761,53056600,5818241,7471812804250519,79559710526150,54357979635132552470,1504042946467580,16015018654079,908741,9943463499894348049905184,256301,2804451035538642252895763,181451,8,6⟩
private def box141761a0 := curve141761a0.asBox
private theorem pass141761a0 : window curve141761a0 box141761a0 qs29 0 7=true := by decide +kernel
private theorem no141761a0 {u v:ℤ} : ¬ Parameters curve141761a0 u v := by
  apply misses (b:=box141761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass141761a0
private def shape141761o0 : Shape 141761:=primeShape curve141761a0 (by
  constructor
  · change Nat.Prime 141761;norm_num
  · decide +kernel) no141761a0
theorem viaConic141761 : PowerfulEuclid.Cube.Primitive.SquareGoal 141761:=squareGoal (by decide +kernel) (clearNorm 141761 141761 (by norm_num) (by decide) (by decide) [shape141761o0] (by decide +kernel))
private def curve141793a0 : Chart := ⟨141793,52497144,9738289,491511196957121,25610561783388,3521765084267299032,-26026171055499,-1356113280691,157593,-29388280099961893782277,273194,-50945802120836519451723,181420,9,6⟩
private def box141793a0 := curve141793a0.asBox
private theorem pass141793a0 : window curve141793a0 box141793a0 qs29 0 7=true := by decide +kernel
private theorem no141793a0 {u v:ℤ} : ¬ Parameters curve141793a0 u v := by
  apply misses (b:=box141793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass141793a0
private def shape141793o0 : Shape 141793:=primeShape curve141793a0 (by
  constructor
  · change Nat.Prime 141793;norm_num
  · decide +kernel) no141793a0
theorem viaConic141793 : PowerfulEuclid.Cube.Primitive.SquareGoal 141793:=squareGoal (by decide +kernel) (clearNorm 141793 141793 (by norm_num) (by decide) (by decide) [shape141793o0] (by decide +kernel))
private def curve141937a0 : Chart := ⟨141937,43849377,30605732,17395329240463936711,1601041651117809296,107011828705677132502199,6431531673946304418,591949134628558039,-27213815,-1076720479637298579797643620334,48661286,1925294311058106423481123772435,181282,11,7⟩
private def box141937a0 := curve141937a0.asBox
private theorem pass141937a0 : window curve141937a0 box141937a0 qs29 0 8=true := by decide +kernel
private theorem no141937a0 {u v:ℤ} : ¬ Parameters curve141937a0 u v := by
  apply misses (b:=box141937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass141937a0
private def shape141937o0 : Shape 141937:=primeShape curve141937a0 (by
  constructor
  · change Nat.Prime 141937;norm_num
  · decide +kernel) no141937a0
theorem viaConic141937 : PowerfulEuclid.Cube.Primitive.SquareGoal 141937:=squareGoal (by decide +kernel) (clearNorm 141937 141937 (by norm_num) (by decide) (by decide) [shape141937o0] (by decide +kernel))
private def shape142001o0 : Shape 142001:=badShape 142001 17 5248960 53252201 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve142001a0 : Chart := ⟨142001,52452376,10587575,29491006107019799062840689010507567956091340458219,5133073234440207587790017184413473461436432787700,202561914792813377916600086295636201385255623686749844,14612983004072820169063624811094790105268572128068,2543470767370028738565431530664091542540696969779,-17681751770880759101701,-1774730336965431640124305478909249735033332398728838478767111578063682064139,-90467756909363509185305,-9080314823142881798705152364621625645212354809320436225593819384845637544196,181221,12,5⟩
private def box142001a0 := curve142001a0.asBox
private theorem pass142001a0 : window curve142001a0 box142001a0 qs29 0 6=true := by decide +kernel
private theorem no142001a0 {u v:ℤ} : ¬ Parameters curve142001a0 u v := by
  apply misses (b:=box142001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142001a0
private def curve142001a1 : Chart := ⟨142001,52452376,10587575,119193673721295307488541509940724942504615751740741582112708539,20746319939637079048339117553721712808314115898771968412286836,818693628703512438588062449101748950041115225912513300006739173820,21734975587575650106358049251256585093550255872494628357714160,3783093039605538381012825774364906041480047326561617134411699,31550874632277506027886070584,4710193672937296889285192872470631257851789295880186622591261804631307534377968051856357471269,209184394383184840105049390381,31228896896978778248354372298735022545240419441009542369823486476226069914151584914764321257232,181221,16,4⟩
private def box142001a1 := curve142001a1.asBox
private theorem pass142001a1 : window curve142001a1 box142001a1 qs29 0 5=true := by decide +kernel
private theorem no142001a1 {u v:ℤ} : ¬ Parameters curve142001a1 u v := by
  apply misses (b:=box142001a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142001a1
private def shape142001o1 : Shape 142001:=doubleShape curve142001a0 curve142001a1 17 8353 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no142001a0 no142001a1
theorem viaConic142001 : PowerfulEuclid.Cube.Primitive.SquareGoal 142001:=squareGoal (by decide +kernel) (clearNorm 142001 17 (by norm_num) (by decide) (by decide) [shape142001o0,shape142001o1] (by decide +kernel))
private def curve142049a0 : Chart := ⟨142049,37212068,38490455,152227666027394029,5814851012132864,890463208534797069650,12492383538873544,477188877427173,-639295,-46716361316511904498150614,-6396309,-467409071455364023414325555,181175,15,5⟩
private def box142049a0 := curve142049a0.asBox
private theorem pass142049a0 : window curve142049a0 box142049a0 qs29 0 6=true := by decide +kernel
private theorem no142049a0 {u v:ℤ} : ¬ Parameters curve142049a0 u v := by
  apply misses (b:=box142049a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142049a0
private def shape142049o0 : Shape 142049:=primeShape curve142049a0 (by
  constructor
  · change Nat.Prime 142049;norm_num
  · decide +kernel) no142049a0
theorem viaConic142049 : PowerfulEuclid.Cube.Primitive.SquareGoal 142049:=squareGoal (by decide +kernel) (clearNorm 142049 142049 (by norm_num) (by decide) (by decide) [shape142049o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,7,3,0,5,3,0,11,3,5,0,3,0,109,3,7,43,3,11,5,3,0,7,3,5,0,3,173,0,3,47]
private def accepted : List ℕ:=[141601,141649,141697,141761,141793,141937,142001,142049]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8849+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8849 {b : ℕ} (lo : 141585≤b) (hi : b<142097) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8849,by omega⟩
  have eq : 16*(8849+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic141601
  · exact viaConic141649
  · exact viaConic141697
  · exact viaConic141761
  · exact viaConic141793
  · exact viaConic141937
  · exact viaConic142001
  · exact viaConic142049
#print axioms conicRange8849
end PrimeQuartic191889.AllSmall
