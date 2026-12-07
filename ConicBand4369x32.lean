import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve70001a0 : Chart := ⟨70001,9819551,15703220,2340,49,7081193,191,4,0,1,1,577993,308035,27,10⟩
private def box70001a0 := curve70001a0.asBox
private theorem pass70001a0 : window curve70001a0 box70001a0 qs29 0 11=true := by decide +kernel
private theorem no70001a0 {u v:ℤ} : ¬ Parameters curve70001a0 u v := by
  apply misses (b:=box70001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70001a0
private def shape70001o0 : Shape 70001:=primeShape curve70001a0 (by
  constructor
  · change Nat.Prime 70001;norm_num
  · decide +kernel) no70001a0
theorem viaConic70001 : PowerfulEuclid.Cube.Primitive.SquareGoal 70001:=squareGoal (by decide +kernel) (clearNorm 70001 70001 (by norm_num) (by decide) (by decide) [shape70001o0] (by decide +kernel))
private def curve70177a0 : Chart := ⟨70177,16272503,8989668,194762268,16272503,745629870349,91337293,7631285,13,4545796217515,-301,-105252666267078,307455,23,9⟩
private def box70177a0 := curve70177a0.asBox
private theorem pass70177a0 : window curve70177a0 box70177a0 qs29 0 10=true := by decide +kernel
private theorem no70177a0 {u v:ℤ} : ¬ Parameters curve70177a0 u v := by
  apply misses (b:=box70177a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70177a0
private def shape70177o0 : Shape 70177:=primeShape curve70177a0 (by
  constructor
  · change Nat.Prime 70177;norm_num
  · decide +kernel) no70177a0
theorem viaConic70177 : PowerfulEuclid.Cube.Primitive.SquareGoal 70177:=squareGoal (by decide +kernel) (clearNorm 70177 70177 (by norm_num) (by decide) (by decide) [shape70177o0] (by decide +kernel))
private def curve70193a0 : Chart := ⟨70193,17960776,4822391,1451557778066719385641887126807760959931,1016617712476651838771611153506703778810,2246873042580010983770362427306771799978946,-676366248269210787992580238730509575283,-473702058920216909827240433378898398359,92704573704725879,-97057096511114729085676383257553465456789182611171087540366,370005386315001152,-387377311108617476300015127238233938805139064942004615485127,307402,34,20⟩
private def box70193a0 := curve70193a0.asBox
private theorem pass70193a0 : window curve70193a0 box70193a0 qs29 0 21=true := by decide +kernel
private theorem no70193a0 {u v:ℤ} : ¬ Parameters curve70193a0 u v := by
  apply misses (b:=box70193a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70193a0
private def curve70193a1 : Chart := ⟨70193,17960776,4822391,435211573081019882941050843640020206618582991351124306,304806187651461785651114516758959117926841688667437995,673666030847315051583136206540725100781109917336426530686,-52129132294032203709316248459682551912221692618317785,-36509328020936325133166099427582925877848729326587729,-907698639917457615335263,73243045465353696671203679939052411424273206082666918202206640477090887313351364,-8971026403305988779389821,723880444271658050224808178824708601434144022507718940088722252818664709912766315,307402,39,17⟩
private def box70193a1 := curve70193a1.asBox
private theorem pass70193a1 : window curve70193a1 box70193a1 qs29 0 18=true := by decide +kernel
private theorem no70193a1 {u v:ℤ} : ¬ Parameters curve70193a1 u v := by
  apply misses (b:=box70193a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70193a1
private def shape70193o0 : Shape 70193:=doubleShape curve70193a0 curve70193a1 17 4129 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no70193a0 no70193a1
private def curve70193a2 : Chart := ⟨70193,6607456,17383511,438765601190627390174632937936554500652258376,65426685345293498104567940439023591582178055,495676991571751027515964555372084856356995094564,163196281816970833609091478204308910776556073,24335070367838299285985127832000120780756516,-97257945161955573940,-17930877258717245736903187340356984447845152520889312970668554311639,-21433901898897323319,-3951642855342294329754281185687621522333935303219410036026433394236,307402,42,15⟩
private def box70193a2 := curve70193a2.asBox
private theorem pass70193a2 : window curve70193a2 box70193a2 qs29 0 16=true := by decide +kernel
private theorem no70193a2 {u v:ℤ} : ¬ Parameters curve70193a2 u v := by
  apply misses (b:=box70193a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70193a2
private def curve70193a3 : Chart := ⟨70193,6607456,17383511,5257811598815178373547552367597628235431444336674467563755742,784020405876236517919561660235321893453860130306581834005415,5939791620352357187135073708428512494288013717053625936065235318,1086263799397851472948590999859725665617330654036631990560321,161978604384470913825583607442137192944284499604652492670348,4574786871061701761609745553,5613999399566557761690524928170873097673480686467865982210294735254161383098674215254237719,32163594343331360518125601245,39469904155220093314101058792204583385686493054537373385895097768088619315485156345387023418,307402,86,7⟩
private def box70193a3 := curve70193a3.asBox
private theorem pass70193a3 : window curve70193a3 box70193a3 qs29 0 8=true := by decide +kernel
private theorem no70193a3 {u v:ℤ} : ¬ Parameters curve70193a3 u v := by
  apply misses (b:=box70193a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70193a3
private def shape70193o1 : Shape 70193:=doubleShape curve70193a2 curve70193a3 17 4129 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no70193a2 no70193a3
theorem viaConic70193 : PowerfulEuclid.Cube.Primitive.SquareGoal 70193:=squareGoal (by decide +kernel) (clearNorm 70193 17 (by norm_num) (by decide) (by decide) [shape70193o0,shape70193o1] (by decide +kernel))
private def curve70241a0 : Chart := ⟨70241,18596905,842636,31032713227100712037141,28721310588997867215,133820203252808061962446700,9044897825222126419837,8371208723608811716,-847830946,-33068528254153887239709465481195265,-2980378455,-116245732256202653145111208738210619,307245,35,4⟩
private def box70241a0 := curve70241a0.asBox
private theorem pass70241a0 : window curve70241a0 box70241a0 qs29 0 5=true := by decide +kernel
private theorem no70241a0 {u v:ℤ} : ¬ Parameters curve70241a0 u v := by
  apply misses (b:=box70241a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70241a0
private def shape70241o0 : Shape 70241:=primeShape curve70241a0 (by
  constructor
  · change Nat.Prime 70241;norm_num
  · decide +kernel) no70241a0
theorem viaConic70241 : PowerfulEuclid.Cube.Primitive.SquareGoal 70241:=squareGoal (by decide +kernel) (clearNorm 70241 70241 (by norm_num) (by decide) (by decide) [shape70241o0] (by decide +kernel))
private def curve70289a0 : Chart := ⟨70289,18558745,1684888,700776487909,386830589680,2328818269148665,-225765673906,-124623286131,7171,-5380141660371778520,-3502,2627423803461437509,307088,25,11⟩
private def box70289a0 := curve70289a0.asBox
private theorem pass70289a0 : window curve70289a0 box70289a0 qs29 0 12=true := by decide +kernel
private theorem no70289a0 {u v:ℤ} : ¬ Parameters curve70289a0 u v := by
  apply misses (b:=box70289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70289a0
private def shape70289o0 : Shape 70289:=primeShape curve70289a0 (by
  constructor
  · change Nat.Prime 70289;norm_num
  · decide +kernel) no70289a0
theorem viaConic70289 : PowerfulEuclid.Cube.Primitive.SquareGoal 70289:=squareGoal (by decide +kernel) (clearNorm 70289 70289 (by norm_num) (by decide) (by decide) [shape70289o0] (by decide +kernel))
private def curve70321a0 : Chart := ⟨70321,17904744,5211575,2488834,52875,10463534142,-314711,-6686,23,-30431420395,7,-9261736642,306983,14,13⟩
private def box70321a0 := curve70321a0.asBox
private theorem pass70321a0 : window curve70321a0 box70321a0 qs29 0 14=true := by decide +kernel
private theorem no70321a0 {u v:ℤ} : ¬ Parameters curve70321a0 u v := by
  apply misses (b:=box70321a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass70321a0
private def shape70321o0 : Shape 70321:=primeShape curve70321a0 (by
  constructor
  · change Nat.Prime 70321;norm_num
  · decide +kernel) no70321a0
theorem viaConic70321 : PowerfulEuclid.Cube.Primitive.SquareGoal 70321:=squareGoal (by decide +kernel) (clearNorm 70321 70321 (by norm_num) (by decide) (by decide) [shape70321o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,7,13,3,5,0,3,59,7,3,11,191,3,19,5,3,0,0,3,5,0,3,7,0,3,0,37,3,13,5,3]
private def accepted : List ℕ:=[70001,70177,70193,70241,70289,70321]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4369+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4369 {b : ℕ} (lo : 69905≤b) (hi : b<70417) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4369,by omega⟩
  have eq : 16*(4369+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic70001
  · exact viaConic70177
  · exact viaConic70193
  · exact viaConic70241
  · exact viaConic70289
  · exact viaConic70321
#print axioms conicRange4369
end PrimeQuartic191889.AllSmall
