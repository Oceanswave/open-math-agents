import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve134033a0 : Chart := ⟨134033,43080064,23494471,34777810320007298639,84473646942884000,227962315023175152398888,6396246017570676027,15536177317559759,36337583,1523498463552036409101533501083,-70803791,-2968537197483924660988472342538,189242,12,6⟩
private def box134033a0 := curve134033a0.asBox
private theorem pass134033a0 : window curve134033a0 box134033a0 qs29 0 7=true := by decide +kernel
private theorem no134033a0 {u v:ℤ} : ¬ Parameters curve134033a0 u v := by
  apply misses (b:=box134033a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass134033a0
private def shape134033o0 : Shape 134033:=primeShape curve134033a0 (by
  constructor
  · change Nat.Prime 134033;norm_num
  · decide +kernel) no134033a0
theorem viaConic134033 : PowerfulEuclid.Cube.Primitive.SquareGoal 134033:=squareGoal (by decide +kernel) (clearNorm 134033 134033 (by norm_num) (by decide) (by decide) [shape134033o0] (by decide +kernel))
private def curve134081a0 : Chart := ⟨134081,49088455,890804,10079098245886638304,91311857434947357,70602831795488527800031,-738845292567921045,-6693588491309441,-21231507,109884079335607013913738533494,5024221,-26002953957230770620884204239,189192,13,4⟩
private def box134081a0 := curve134081a0.asBox
private theorem pass134081a0 : window curve134081a0 box134081a0 qs29 0 5=true := by decide +kernel
private theorem no134081a0 {u v:ℤ} : ¬ Parameters curve134081a0 u v := by
  apply misses (b:=box134081a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass134081a0
private def shape134081o0 : Shape 134081:=primeShape curve134081a0 (by
  constructor
  · change Nat.Prime 134081;norm_num
  · decide +kernel) no134081a0
theorem viaConic134081 : PowerfulEuclid.Cube.Primitive.SquareGoal 134081:=squareGoal (by decide +kernel) (clearNorm 134081 134081 (by norm_num) (by decide) (by decide) [shape134081o0] (by decide +kernel))
private def curve134129a0 : Chart := ⟨134129,46586108,15581855,18926688305907220201,70627932812696714,129020010690054777504880,-1175999048008692702,-4388426565075827,38174701,-306030743832456428739851801112,-38635820,309727343592734275473061099141,189141,8,7⟩
private def box134129a0 := curve134129a0.asBox
private theorem pass134129a0 : window curve134129a0 box134129a0 qs29 0 8=true := by decide +kernel
private theorem no134129a0 {u v:ℤ} : ¬ Parameters curve134129a0 u v := by
  apply misses (b:=box134129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass134129a0
private def shape134129o0 : Shape 134129:=primeShape curve134129a0 (by
  constructor
  · change Nat.Prime 134129;norm_num
  · decide +kernel) no134129a0
theorem viaConic134129 : PowerfulEuclid.Cube.Primitive.SquareGoal 134129:=squareGoal (by decide +kernel) (clearNorm 134129 134129 (by norm_num) (by decide) (by decide) [shape134129o0] (by decide +kernel))
private def curve134161a0 : Chart := ⟨134161,49118940,1454959,28692845267920,6034914618291,195309524843291430,-8609431168251,-1810806196712,-39326,2304645014199594514335,31009,-1817238906710960339089,189107,9,8⟩
private def box134161a0 := curve134161a0.asBox
private theorem pass134161a0 : window curve134161a0 box134161a0 qs29 0 9=true := by decide +kernel
private theorem no134161a0 {u v:ℤ} : ¬ Parameters curve134161a0 u v := by
  apply misses (b:=box134161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass134161a0
private def shape134161o0 : Shape 134161:=primeShape curve134161a0 (by
  constructor
  · change Nat.Prime 134161;norm_num
  · decide +kernel) no134161a0
theorem viaConic134161 : PowerfulEuclid.Cube.Primitive.SquareGoal 134161:=squareGoal (by decide +kernel) (clearNorm 134161 134161 (by norm_num) (by decide) (by decide) [shape134161o0] (by decide +kernel))
private def curve134177a0 : Chart := ⟨134177,46392892,16228087,4171715955209039181917522,1163650483437480845440907,24228284095870534347762781232,1480672815866896782189791,413016048191112753452179,4346142599,37374122246822927744928049496803569123,33256173672,285982402087976712362086610681388667345,189090,15,6⟩
private def box134177a0 := curve134177a0.asBox
private theorem pass134177a0 : window curve134177a0 box134177a0 qs29 0 7=true := by decide +kernel
private theorem no134177a0 {u v:ℤ} : ¬ Parameters curve134177a0 u v := by
  apply misses (b:=box134177a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass134177a0
private def shape134177o0 : Shape 134177:=primeShape curve134177a0 (by
  constructor
  · change Nat.Prime 134177;norm_num
  · decide +kernel) no134177a0
theorem viaConic134177 : PowerfulEuclid.Cube.Primitive.SquareGoal 134177:=squareGoal (by decide +kernel) (clearNorm 134177 134177 (by norm_num) (by decide) (by decide) [shape134177o0] (by decide +kernel))
private def curve134257a0 : Chart := ⟨134257,41077727,27066492,3911376610763676584,8139768782992649,25034306266887924941721,1493424724741251031,3107890945797930,96591,923264051421401987741739817,-48660016,-465116248039571424521382565281,189006,19,4⟩
private def box134257a0 := curve134257a0.asBox
private theorem pass134257a0 : window curve134257a0 box134257a0 qs29 0 5=true := by decide +kernel
private theorem no134257a0 {u v:ℤ} : ¬ Parameters curve134257a0 u v := by
  apply misses (b:=box134257a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass134257a0
private def shape134257o0 : Shape 134257:=primeShape curve134257a0 (by
  constructor
  · change Nat.Prime 134257;norm_num
  · decide +kernel) no134257a0
theorem viaConic134257 : PowerfulEuclid.Cube.Primitive.SquareGoal 134257:=squareGoal (by decide +kernel) (clearNorm 134257 134257 (by norm_num) (by decide) (by decide) [shape134257o0] (by decide +kernel))
private def curve134353a0 : Chart := ⟨134353,44488044,21118321,42699514,820125,282141372432,15945265,306259,34,3582238531575,69,7269837019961,188904,8,8⟩
private def box134353a0 := curve134353a0.asBox
private theorem pass134353a0 : window curve134353a0 box134353a0 qs29 0 9=true := by decide +kernel
private theorem no134353a0 {u v:ℤ} : ¬ Parameters curve134353a0 u v := by
  apply misses (b:=box134353a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass134353a0
private def shape134353o0 : Shape 134353:=primeShape curve134353a0 (by
  constructor
  · change Nat.Prime 134353;norm_num
  · decide +kernel) no134353a0
theorem viaConic134353 : PowerfulEuclid.Cube.Primitive.SquareGoal 134353:=squareGoal (by decide +kernel) (clearNorm 134353 134353 (by norm_num) (by decide) (by decide) [shape134353o0] (by decide +kernel))
private def curve134369a0 : Chart := ⟨134369,44940247,20159620,434148985578840713143,21408614238286627,2910361324995754303453780,-16043793054945469027,-791146329581496,-117538609,12641415854868400970744987917432,-190169356,20452938251536678278678193243599,188887,15,4⟩
private def box134369a0 := curve134369a0.asBox
private theorem pass134369a0 : window curve134369a0 box134369a0 qs29 0 5=true := by decide +kernel
private theorem no134369a0 {u v:ℤ} : ¬ Parameters curve134369a0 u v := by
  apply misses (b:=box134369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass134369a0
private def shape134369o0 : Shape 134369:=primeShape curve134369a0 (by
  constructor
  · change Nat.Prime 134369;norm_num
  · decide +kernel) no134369a0
theorem viaConic134369 : PowerfulEuclid.Cube.Primitive.SquareGoal 134369:=squareGoal (by decide +kernel) (clearNorm 134369 134369 (by norm_num) (by decide) (by decide) [shape134369o0] (by decide +kernel))
private def curve134401a0 : Chart := ⟨134401,25149465,42370676,2272613,19881,11227309992,667918,5843,1,3299691780,107,353067020461,188854,126,0⟩
private def box134401a0 := curve134401a0.asBox
private theorem pass134401a0 : window curve134401a0 box134401a0 qs29 0 1=true := by decide +kernel
private theorem no134401a0 {u v:ℤ} : ¬ Parameters curve134401a0 u v := by
  apply misses (b:=box134401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤0 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass134401a0
private def shape134401o0 : Shape 134401:=primeShape curve134401a0 (by
  constructor
  · change Nat.Prime 134401;norm_num
  · decide +kernel) no134401a0
theorem viaConic134401 : PowerfulEuclid.Cube.Primitive.SquareGoal 134401:=squareGoal (by decide +kernel) (clearNorm 134401 134401 (by norm_num) (by decide) (by decide) [shape134401o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,157,151,3,11,5,3,13,0,3,5,0,3,7,0,3,0,0,3,103,5,3,0,19,3,5,11,3,0,0,3,0]
private def accepted : List ℕ:=[134033,134081,134129,134161,134177,134257,134353,134369,134401]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8369+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8369 {b : ℕ} (lo : 133905≤b) (hi : b<134417) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8369,by omega⟩
  have eq : 16*(8369+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic134033
  · exact viaConic134081
  · exact viaConic134129
  · exact viaConic134161
  · exact viaConic134177
  · exact viaConic134257
  · exact viaConic134353
  · exact viaConic134369
  · exact viaConic134401
#print axioms conicRange8369
end PrimeQuartic191889.AllSmall
