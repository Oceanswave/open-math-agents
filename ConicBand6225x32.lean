import WiderConicSearch
import ConicValue100049
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve99713a0 : Chart := ⟨99713,31326361,3173924,124449791942047974964138648981,7822954224753283262659547375,690708112967879775314762757439736,59705879885553361489884515723,3753130945456327354559104046,644954488532,213720683681672122480369316241676619430823571,10445533616789,3461370725679150854784497666429179946167403860,236246,24,4⟩
private def box99713a0 := curve99713a0.asBox
private theorem pass99713a0 : window curve99713a0 box99713a0 qs29 0 5=true := by decide +kernel
private theorem no99713a0 {u v:ℤ} : ¬ Parameters curve99713a0 u v := by
  apply misses (b:=box99713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass99713a0
private def shape99713o0 : Shape 99713:=primeShape curve99713a0 (by
  constructor
  · change Nat.Prime 99713;norm_num
  · decide +kernel) no99713a0
theorem viaConic99713 : PowerfulEuclid.Cube.Primitive.SquareGoal 99713:=squareGoal (by decide +kernel) (clearNorm 99713 99713 (by norm_num) (by decide) (by decide) [shape99713o0] (by decide +kernel))
private def curve99761a0 : Chart := ⟨99761,30040855,9507584,61746677143439059149052,18162599154047477982995,288617946732920882620993535,-7584513927918225202995,-2230961933887742504462,1334533436,-47311525756794619325904885109712011,-2671463671,94708022196648512399976623569605705,236160,15,9⟩
private def box99761a0 := curve99761a0.asBox
private theorem pass99761a0 : window curve99761a0 box99761a0 qs29 0 10=true := by decide +kernel
private theorem no99761a0 {u v:ℤ} : ¬ Parameters curve99761a0 u v := by
  apply misses (b:=box99761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass99761a0
private def shape99761o0 : Shape 99761:=primeShape curve99761a0 (by
  constructor
  · change Nat.Prime 99761;norm_num
  · decide +kernel) no99761a0
theorem viaConic99761 : PowerfulEuclid.Cube.Primitive.SquareGoal 99761:=squareGoal (by decide +kernel) (clearNorm 99761 99761 (by norm_num) (by decide) (by decide) [shape99761o0] (by decide +kernel))
private def curve99793a0 : Chart := ⟨99793,30318156,8637839,72028648811156897,5964507736283250,385738180646434345752,-21860548146220381,-1810215944483017,-1050890,123028482394066941025227077,4049027,-474022635083216781983416072,236103,12,9⟩
private def box99793a0 := curve99793a0.asBox
private theorem pass99793a0 : window curve99793a0 box99793a0 qs29 0 10=true := by decide +kernel
private theorem no99793a0 {u v:ℤ} : ¬ Parameters curve99793a0 u v := by
  apply misses (b:=box99793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass99793a0
private def shape99793o0 : Shape 99793:=primeShape curve99793a0 (by
  constructor
  · change Nat.Prime 99793;norm_num
  · decide +kernel) no99793a0
theorem viaConic99793 : PowerfulEuclid.Cube.Primitive.SquareGoal 99793:=squareGoal (by decide +kernel) (clearNorm 99793 99793 (by norm_num) (by decide) (by decide) [shape99793o0] (by decide +kernel))
private def curve99809a0 : Chart := ⟨99809,31147652,4909655,1217836030652061341662359,917492134679197681883456,3000725801442355100829244370,558953425670049544832932,421103792954523199282727,-5385154543,-7416709811856614341433330159001595601,-9275869459,-12775201060755593817104465873923298206,236075,19,17⟩
private def box99809a0 := curve99809a0.asBox
private theorem pass99809a0 : window curve99809a0 box99809a0 qs29 0 18=true := by decide +kernel
private theorem no99809a0 {u v:ℤ} : ¬ Parameters curve99809a0 u v := by
  apply misses (b:=box99809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass99809a0
private def shape99809o0 : Shape 99809:=primeShape curve99809a0 (by
  constructor
  · change Nat.Prime 99809;norm_num
  · decide +kernel) no99809a0
theorem viaConic99809 : PowerfulEuclid.Cube.Primitive.SquareGoal 99809:=squareGoal (by decide +kernel) (clearNorm 99809 99809 (by norm_num) (by decide) (by decide) [shape99809o0] (by decide +kernel))
private def shape100081o0 : Shape 100081:=badShape 100081 41 4490145 31341196 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve100081a0 : Chart := ⟨100081,22849596,21916385,3380196060418774996449914992825268259953157896203,1217741918492067403391127124043702873230476807300,6838488082167195739494121518812115572795340146141742,1040116547344023574826203565086236782809752192516,374710075149054316136769612842750579301346880467,-1264861491149251615210,-2661602399851639547307455986693795124631567889200797554712579745153556699,-16971729838084521989429,-35712998761339646839671675200045032754337766628024876874227570822151782047,235594,21,16⟩
private def box100081a0 := curve100081a0.asBox
private theorem pass100081a0 : window curve100081a0 box100081a0 qs29 0 17=true := by decide +kernel
private theorem no100081a0 {u v:ℤ} : ¬ Parameters curve100081a0 u v := by
  apply misses (b:=box100081a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass100081a0
private def curve100081a1 : Chart := ⟨100081,22849596,21916385,203076741404854376902965862863382985702101735109659845349853334467,73159975415376894993872700828229389545916265837441254825007792500,410845362529500265926769535610178802548156625526085940652233666874138,-98788702278947557088376800029181467752241591421025271027859238640,-35589398274006509949978354986762678744849258942654014266623930197,442990126270251466691249737703,-88535925192851061115465841525028173391182680650526550724071023035358304042053392789680062598423199,2730218413321295276657283876785,-545660950137053496114040324581432289042570516885752855425241453925120077939816345652587992623917538,235594,147,2⟩
private def box100081a1 := curve100081a1.asBox
private theorem pass100081a1 : window curve100081a1 box100081a1 qs29 0 3=true := by decide +kernel
private theorem no100081a1 {u v:ℤ} : ¬ Parameters curve100081a1 u v := by
  apply misses (b:=box100081a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass100081a1
private def shape100081o1 : Shape 100081:=doubleShape curve100081a0 curve100081a1 41 2441 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no100081a0 no100081a1
theorem viaConic100081 : PowerfulEuclid.Cube.Primitive.SquareGoal 100081:=squareGoal (by decide +kernel) (clearNorm 100081 41 (by norm_num) (by decide) (by decide) [shape100081o0,shape100081o1] (by decide +kernel))
private def ws : Array ℕ:=#[103,7,3,11,5,3,13,0,3,5,0,3,0,0,3,7,61,3,23,5,3,37,7,3,5,11,3,167,0,3,0,199]
private def accepted : List ℕ:=[99713,99761,99793,99809,100049,100081]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6225+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6225 {b : ℕ} (lo : 99601≤b) (hi : b<100113) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6225,by omega⟩
  have eq : 16*(6225+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic99713
  · exact viaConic99761
  · exact viaConic99793
  · exact viaConic99809
  · exact conicValue100049
  · exact viaConic100081
#print axioms conicRange6225
end PrimeQuartic191889.AllSmall
