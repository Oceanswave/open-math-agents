import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve94993a0 : Chart := ⟨94993,27637209,9662824,88910988305833505185,11164603772799,467414854367733818313564,-7310132242574625214,-917937496481,124033248,-4766618809236644316145313955437,-74120443,2848461226724890478931283995329,244996,11,10⟩
private def box94993a0 := curve94993a0.asBox
private theorem pass94993a0 : window curve94993a0 box94993a0 qs29 0 11=true := by decide +kernel
private theorem no94993a0 {u v:ℤ} : ¬ Parameters curve94993a0 u v := by
  apply misses (b:=box94993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94993a0
private def shape94993o0 : Shape 94993:=primeShape curve94993a0 (by
  constructor
  · change Nat.Prime 94993;norm_num
  · decide +kernel) no94993a0
theorem viaConic94993 : PowerfulEuclid.Cube.Primitive.SquareGoal 94993:=squareGoal (by decide +kernel) (clearNorm 94993 94993 (by norm_num) (by decide) (by decide) [shape94993o0] (by decide +kernel))
private def curve95009a0 : Chart := ⟨95009,29134415,2967248,14583276832496328,607150545196733,78312118373297913739,493023827295451,20526229391078,522418,1383120100665330458051461,1467495,3885244827180283069377833,244965,11,9⟩
private def box95009a0 := curve95009a0.asBox
private theorem pass95009a0 : window curve95009a0 box95009a0 qs29 0 10=true := by decide +kernel
private theorem no95009a0 {u v:ℤ} : ¬ Parameters curve95009a0 u v := by
  apply misses (b:=box95009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass95009a0
private def shape95009o0 : Shape 95009:=primeShape curve95009a0 (by
  constructor
  · change Nat.Prime 95009;norm_num
  · decide +kernel) no95009a0
theorem viaConic95009 : PowerfulEuclid.Cube.Primitive.SquareGoal 95009:=squareGoal (by decide +kernel) (clearNorm 95009 95009 (by norm_num) (by decide) (by decide) [shape95009o0] (by decide +kernel))
private def curve95089a0 : Chart := ⟨95089,29010212,4265505,117431714497411,2606211137024,630276817498757550,-12479082889222,-276953503957,-105717,7080654957918373835282,-140476,9408724101786292487349,244810,12,8⟩
private def box95089a0 := curve95089a0.asBox
private theorem pass95089a0 : window curve95089a0 box95089a0 qs29 0 9=true := by decide +kernel
private theorem no95089a0 {u v:ℤ} : ¬ Parameters curve95089a0 u v := by
  apply misses (b:=box95089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass95089a0
private def shape95089o0 : Shape 95089:=primeShape curve95089a0 (by
  constructor
  · change Nat.Prime 95089;norm_num
  · decide +kernel) no95089a0
theorem viaConic95089 : PowerfulEuclid.Cube.Primitive.SquareGoal 95089:=squareGoal (by decide +kernel) (clearNorm 95089 95089 (by norm_num) (by decide) (by decide) [shape95089o0] (by decide +kernel))
private def curve95153a0 : Chart := ⟨95153,28951076,4833151,54824391572561411863,5287023823399768384,288803635320174987598102,27268188186589646305,2629624450508280167,-43165033,-6200364124346096314588742870281,112434795,16150495454184127420475754389618,244687,16,7⟩
private def box95153a0 := curve95153a0.asBox
private theorem pass95153a0 : window curve95153a0 box95153a0 qs29 0 8=true := by decide +kernel
private theorem no95153a0 {u v:ℤ} : ¬ Parameters curve95153a0 u v := by
  apply misses (b:=box95153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass95153a0
private def shape95153o0 : Shape 95153:=primeShape curve95153a0 (by
  constructor
  · change Nat.Prime 95153;norm_num
  · decide +kernel) no95153a0
theorem viaConic95153 : PowerfulEuclid.Cube.Primitive.SquareGoal 95153:=squareGoal (by decide +kernel) (clearNorm 95153 95153 (by norm_num) (by decide) (by decide) [shape95153o0] (by decide +kernel))
private def curve95233a0 : Chart := ⟨95233,29385639,427996,152105107,13519089,820203748524,33428306,2971105,83,14961337338296,167,30102931752957,244533,10,9⟩
private def box95233a0 := curve95233a0.asBox
private theorem pass95233a0 : window curve95233a0 box95233a0 qs29 0 10=true := by decide +kernel
private theorem no95233a0 {u v:ℤ} : ¬ Parameters curve95233a0 u v := by
  apply misses (b:=box95233a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass95233a0
private def shape95233o0 : Shape 95233:=primeShape curve95233a0 (by
  constructor
  · change Nat.Prime 95233;norm_num
  · decide +kernel) no95233a0
theorem viaConic95233 : PowerfulEuclid.Cube.Primitive.SquareGoal 95233:=squareGoal (by decide +kernel) (clearNorm 95233 95233 (by norm_num) (by decide) (by decide) [shape95233o0] (by decide +kernel))
private def curve95297a0 : Chart := ⟨95297,27506567,10432172,144316452896407663573497071259676247078763,61486938831168369932246578034998339543681,532683718884065974479319627704434280788326648,36107544996002722206960799466081259341489,15383848244292199501400129268037862005270,-4180281606862472639,-557130683443198060683439056215964401091702428183551867601042277,-2828949396147766354,-377030702408819693996031096680163628207085567716446084891596263,244409,15,14⟩
private def box95297a0 := curve95297a0.asBox
private theorem pass95297a0 : window curve95297a0 box95297a0 qs29 0 15=true := by decide +kernel
private theorem no95297a0 {u v:ℤ} : ¬ Parameters curve95297a0 u v := by
  apply misses (b:=box95297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass95297a0
private def curve95297a1 : Chart := ⟨95297,27506567,10432172,6286377214546354381897979021255302883917406486630361144190392806621,2678350829048708050712613814130874149191614857246098782091657937761,23203527565608306496512013753691831133929955345413554085874420548219176,-1907951755924152556598490282431750609168415467847770569048213216993,-812894930237360644138873355454447475732324526547745615124144384832,-10649810154713260885230588551171,75000270920458680501981591380433218418482860134346821982550611181103068782457276702028111609360794537,31797771438861708965506684127967,-223932768559822434733098227646140562468846554689269156865394671681348759249173587176489734175355891218,244409,16,12⟩
private def box95297a1 := curve95297a1.asBox
private theorem pass95297a1 : window curve95297a1 box95297a1 qs29 0 13=true := by decide +kernel
private theorem no95297a1 {u v:ℤ} : ¬ Parameters curve95297a1 u v := by
  apply misses (b:=box95297a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass95297a1
private def shape95297o0 : Shape 95297:=doubleShape curve95297a0 curve95297a1 233 409 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no95297a0 no95297a1
private def shape95297o1 : Shape 95297:=badShape 95297 233 14893252 25369913 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic95297 : PowerfulEuclid.Cube.Primitive.SquareGoal 95297:=squareGoal (by decide +kernel) (clearNorm 95297 233 (by norm_num) (by decide) (by decide) [shape95297o0,shape95297o1] (by decide +kernel))
private def curve95393a0 : Chart := ⟨95393,28729316,6533449,7927576929246372071,10679857506414272,42478543721682249246406,-3319299279441146446,-4471687079414441,28640548,-509397594131841690501962896937,-34935973,621367321423283511881509118275,244225,12,9⟩
private def box95393a0 := curve95393a0.asBox
private theorem pass95393a0 : window curve95393a0 box95393a0 qs29 0 10=true := by decide +kernel
private theorem no95393a0 {u v:ℤ} : ¬ Parameters curve95393a0 u v := by
  apply misses (b:=box95393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass95393a0
private def shape95393o0 : Shape 95393:=primeShape curve95393a0 (by
  constructor
  · change Nat.Prime 95393;norm_num
  · decide +kernel) no95393a0
theorem viaConic95393 : PowerfulEuclid.Cube.Primitive.SquareGoal 95393:=squareGoal (by decide +kernel) (clearNorm 95393 95393 (by norm_num) (by decide) (by decide) [shape95393o0] (by decide +kernel))
private def curve95441a0 : Chart := ⟨95441,25335664,15082265,728180509770234684951073,15998990100161469723000,3616109740676877522187639616,226117387321167544160105,4968067385334476666137,-308985253,-346955888176317660532791224594727489,12607916204,14157280071264137131110104319175608169,244133,14,10⟩
private def box95441a0 := curve95441a0.asBox
private theorem pass95441a0 : window curve95441a0 box95441a0 qs29 0 11=true := by decide +kernel
private theorem no95441a0 {u v:ℤ} : ¬ Parameters curve95441a0 u v := by
  apply misses (b:=box95441a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass95441a0
private def shape95441o0 : Shape 95441:=primeShape curve95441a0 (by
  constructor
  · change Nat.Prime 95441;norm_num
  · decide +kernel) no95441a0
theorem viaConic95441 : PowerfulEuclid.Cube.Primitive.SquareGoal 95441:=squareGoal (by decide +kernel) (clearNorm 95441 95441 (by norm_num) (by decide) (by decide) [shape95441o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,0,3,101,19,3,0,5,3,7,0,3,5,31,3,0,7,3,151,0,3,13,5,3,127,0,3,5,0,3,7,0]
private def accepted : List ℕ:=[94993,95009,95089,95153,95233,95297,95393,95441,95489]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5937+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5937 {b : ℕ} (lo : 94993≤b) (hi : b<95505) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5937,by omega⟩
  have eq : 16*(5937+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic94993
  · exact viaConic95009
  · exact viaConic95089
  · exact viaConic95153
  · exact viaConic95233
  · exact viaConic95297
  · exact viaConic95393
  · exact viaConic95441
  · have sz:(95489:ℕ).primeFactors.card=3:=by decide +kernel
    omega
#print axioms conicRange5937
end PrimeQuartic191889.AllSmall
