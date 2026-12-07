import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve139057a0 : Chart := ⟨139057,31665087,41063932,1258637006128451933645528439804531696431,280081308917452668475115148760189322469,4327474148762572205435912874368737282532748,618395058977819393238244555190652691669,137609888079928852389351159982706730902,82604618489818509,175632274730071371956051907412436160929788590278078465503949,213650572248248276,454259540051823410450538088405966295577587253763422710108047,184091,40,3⟩
private def box139057a0 := curve139057a0.asBox
private theorem pass139057a0 : window curve139057a0 box139057a0 qs29 0 4=true := by decide +kernel
private theorem no139057a0 {u v:ℤ} : ¬ Parameters curve139057a0 u v := by
  apply misses (b:=box139057a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139057a0
private def curve139057a1 : Chart := ⟨139057,31665087,41063932,13429875098359146030038753026715318960777441631718981770728957729,2988516131204910983050081064488405304735747535496946283260136429,46174899535194626381114462654879031679268681082957751294192352629524,-673390738908788920063624373683876103100965555835832587869734697,-149847937608800901423628102242076457731834376448259722012461428,162549505671630562656960366210,-376345543719941298765419361961410531819385834959093475621145065587822210791223604178215650372199,-1140244052584217552612078214911,2639969689050436447288381637095265349679617609715658571675566813397557086610019068287584108641549,184091,15,9⟩
private def box139057a1 := curve139057a1.asBox
private theorem pass139057a1 : window curve139057a1 box139057a1 qs29 0 10=true := by decide +kernel
private theorem no139057a1 {u v:ℤ} : ¬ Parameters curve139057a1 u v := by
  apply misses (b:=box139057a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139057a1
private def shape139057o0 : Shape 139057:=doubleShape curve139057a0 curve139057a1 241 577 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no139057a0 no139057a1
private def shape139057o1 : Shape 139057:=badShape 139057 241 31959188 40835457 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic139057 : PowerfulEuclid.Cube.Primitive.SquareGoal 139057:=squareGoal (by decide +kernel) (clearNorm 139057 241 (by norm_num) (by decide) (by decide) [shape139057o0,shape139057o1] (by decide +kernel))
private def curve139121a0 : Chart := ⟨139121,50803756,10564895,144174982075586696,395851108640625,1027041679019522058614,-52778633372642425,-144910581796669,4067734,-1529356905293229017267140591,-1737169,653128106658727772931303117,184027,8,7⟩
private def box139121a0 := curve139121a0.asBox
private theorem pass139121a0 : window curve139121a0 box139121a0 qs29 0 8=true := by decide +kernel
private theorem no139121a0 {u v:ℤ} : ¬ Parameters curve139121a0 u v := by
  apply misses (b:=box139121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139121a0
private def shape139121o0 : Shape 139121:=primeShape curve139121a0 (by
  constructor
  · change Nat.Prime 139121;norm_num
  · decide +kernel) no139121a0
theorem viaConic139121 : PowerfulEuclid.Cube.Primitive.SquareGoal 139121:=squareGoal (by decide +kernel) (clearNorm 139121 139121 (by norm_num) (by decide) (by decide) [shape139121o0] (by decide +kernel))
private def curve139169a0 : Chart := ⟨139169,50417120,12391153,1723131310304159353134911,228525629527576740207320,11717757062581404336002599820,159856454875126399333076,21200529968860344569311,-831082389,-903442200302672022542467766161822942,15196560367,16519678574244052549606602516552401917,183980,8,8⟩
private def box139169a0 := curve139169a0.asBox
private theorem pass139169a0 : window curve139169a0 box139169a0 qs29 0 9=true := by decide +kernel
private theorem no139169a0 {u v:ℤ} : ¬ Parameters curve139169a0 u v := by
  apply misses (b:=box139169a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139169a0
private def shape139169o0 : Shape 139169:=primeShape curve139169a0 (by
  constructor
  · change Nat.Prime 139169;norm_num
  · decide +kernel) no139169a0
theorem viaConic139169 : PowerfulEuclid.Cube.Primitive.SquareGoal 139169:=squareGoal (by decide +kernel) (clearNorm 139169 139169 (by norm_num) (by decide) (by decide) [shape139169o0] (by decide +kernel))
private def curve139201a0 : Chart := ⟨139201,51930055,745524,462775848488,1363938029,3334723375510287,202471022907,596742308,2044,2982173430056502439,-11637,-16978254503702308651,183948,11,4⟩
private def box139201a0 := curve139201a0.asBox
private theorem pass139201a0 : window curve139201a0 box139201a0 qs29 0 5=true := by decide +kernel
private theorem no139201a0 {u v:ℤ} : ¬ Parameters curve139201a0 u v := by
  apply misses (b:=box139201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139201a0
private def shape139201o0 : Shape 139201:=primeShape curve139201a0 (by
  constructor
  · change Nat.Prime 139201;norm_num
  · decide +kernel) no139201a0
theorem viaConic139201 : PowerfulEuclid.Cube.Primitive.SquareGoal 139201:=squareGoal (by decide +kernel) (clearNorm 139201 139201 (by norm_num) (by decide) (by decide) [shape139201o0] (by decide +kernel))
private def curve139297a0 : Chart := ⟨139297,46771857,22699432,2343071,109296,15639431049,211956,9887,2,2829509859,7,9903284506,183853,74,0⟩
private def box139297a0 := curve139297a0.asBox
private theorem pass139297a0 : window curve139297a0 box139297a0 qs29 0 1=true := by decide +kernel
private theorem no139297a0 {u v:ℤ} : ¬ Parameters curve139297a0 u v := by
  apply misses (b:=box139297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤0 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139297a0
private def shape139297o0 : Shape 139297:=primeShape curve139297a0 (by
  constructor
  · change Nat.Prime 139297;norm_num
  · decide +kernel) no139297a0
theorem viaConic139297 : PowerfulEuclid.Cube.Primitive.SquareGoal 139297:=squareGoal (by decide +kernel) (clearNorm 139297 139297 (by norm_num) (by decide) (by decide) [shape139297o0] (by decide +kernel))
private def curve139313a0 : Chart := ⟨139313,44339839,27162124,6708543773669701017132973036628,1622633316475552264880138671875,35880410775002779725775650117309349,1658036820446365415971256463233,401038716533226628155607653917,-4864307603528,-43136444907738242321244675813179323554394687849,-50777115938601,-450289011877184702132945334037071967279956593866,183837,21,4⟩
private def box139313a0 := curve139313a0.asBox
private theorem pass139313a0 : window curve139313a0 box139313a0 qs29 0 5=true := by decide +kernel
private theorem no139313a0 {u v:ℤ} : ¬ Parameters curve139313a0 u v := by
  apply misses (b:=box139313a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139313a0
private def shape139313o0 : Shape 139313:=primeShape curve139313a0 (by
  constructor
  · change Nat.Prime 139313;norm_num
  · decide +kernel) no139313a0
theorem viaConic139313 : PowerfulEuclid.Cube.Primitive.SquareGoal 139313:=squareGoal (by decide +kernel) (clearNorm 139313 139313 (by norm_num) (by decide) (by decide) [shape139313o0] (by decide +kernel))
private def curve139361a0 : Chart := ⟨139361,19009784,48427535,111614721121350424302822995,2044169924255237127356674,463295937887733105874511954954,27213579927190110185992691,498403625073762068189853,334895798,37829655728659831906157178319018838827,-516627337223,-58357956187794081441525759166025397312290,183790,58,1⟩
private def box139361a0 := curve139361a0.asBox
private theorem pass139361a0 : window curve139361a0 box139361a0 qs29 0 2=true := by decide +kernel
private theorem no139361a0 {u v:ℤ} : ¬ Parameters curve139361a0 u v := by
  apply misses (b:=box139361a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139361a0
private def shape139361o0 : Shape 139361:=primeShape curve139361a0 (by
  constructor
  · change Nat.Prime 139361;norm_num
  · decide +kernel) no139361a0
theorem viaConic139361 : PowerfulEuclid.Cube.Primitive.SquareGoal 139361:=squareGoal (by decide +kernel) (clearNorm 139361 139361 (by norm_num) (by decide) (by decide) [shape139361o0] (by decide +kernel))
private def curve139393a0 : Chart := ⟨139393,45454256,25345089,3378710206574712830483,318789604422643321000,21440002735043285626645272,1268806185647708833656,119714979172982765147,-185640291,-1494656587070414059332204377469475,243532255,1960765559777439584238076453812564,183758,31,2⟩
private def box139393a0 := curve139393a0.asBox
private theorem pass139393a0 : window curve139393a0 box139393a0 qs29 0 3=true := by decide +kernel
private theorem no139393a0 {u v:ℤ} : ¬ Parameters curve139393a0 u v := by
  apply misses (b:=box139393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139393a0
private def shape139393o0 : Shape 139393:=primeShape curve139393a0 (by
  constructor
  · change Nat.Prime 139393;norm_num
  · decide +kernel) no139393a0
theorem viaConic139393 : PowerfulEuclid.Cube.Primitive.SquareGoal 139393:=squareGoal (by decide +kernel) (clearNorm 139393 139393 (by norm_num) (by decide) (by decide) [shape139393o0] (by decide +kernel))
private def curve139409a0 : Chart := ⟨139409,29295560,43025177,5787518362783770679,70923854389840910,30753810620363140758670,-738939727262353108,-9055427617514401,3680131,-14450366030923545244835744982,-40236305,157991477744101826307952273981,183742,16,5⟩
private def box139409a0 := curve139409a0.asBox
private theorem pass139409a0 : window curve139409a0 box139409a0 qs29 0 6=true := by decide +kernel
private theorem no139409a0 {u v:ℤ} : ¬ Parameters curve139409a0 u v := by
  apply misses (b:=box139409a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139409a0
private def shape139409o0 : Shape 139409:=primeShape curve139409a0 (by
  constructor
  · change Nat.Prime 139409;norm_num
  · decide +kernel) no139409a0
theorem viaConic139409 : PowerfulEuclid.Cube.Primitive.SquareGoal 139409:=squareGoal (by decide +kernel) (clearNorm 139409 139409 (by norm_num) (by decide) (by decide) [shape139409o0] (by decide +kernel))
private def curve139457a0 : Chart := ⟨139457,51733433,5987252,129754350000646639687,109179419549238005648,291010402178942124023021,-11493668595830320113,-9671136773278167929,42913442,-1106212616119580403212017552243,-83572585,2154314442750269330802470002437,183695,22,14⟩
private def box139457a0 := curve139457a0.asBox
private theorem pass139457a0 : window curve139457a0 box139457a0 qs29 0 15=true := by decide +kernel
private theorem no139457a0 {u v:ℤ} : ¬ Parameters curve139457a0 u v := by
  apply misses (b:=box139457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass139457a0
private def shape139457o0 : Shape 139457:=primeShape curve139457a0 (by
  constructor
  · change Nat.Prime 139457;norm_num
  · decide +kernel) no139457a0
theorem viaConic139457 : PowerfulEuclid.Cube.Primitive.SquareGoal 139457:=squareGoal (by decide +kernel) (clearNorm 139457 139457 (by norm_num) (by decide) (by decide) [shape139457o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,0,11,3,5,0,3,7,0,3,0,13,3,11,5,3,0,0,3,5,0,3,0,0,3,19,0,3,7,5,3]
private def accepted : List ℕ:=[139057,139121,139169,139201,139297,139313,139361,139393,139409,139457]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8689+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8689 {b : ℕ} (lo : 139025≤b) (hi : b<139537) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8689,by omega⟩
  have eq : 16*(8689+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic139057
  · exact viaConic139121
  · exact viaConic139169
  · exact viaConic139201
  · exact viaConic139297
  · exact viaConic139313
  · exact viaConic139361
  · exact viaConic139393
  · exact viaConic139409
  · exact viaConic139457
#print axioms conicRange8689
end PrimeQuartic191889.AllSmall
