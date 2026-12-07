import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve116497a0 : Chart := ⟨116497,15778828,36497583,643607889747522462057678588934247112964898267,73103610125836395583854280675882632656785572,1737046441019422682218567652443984236605471336734,-127401979254603071246031683404201929765329199,-14470836621257021393757147099035770486591681,-137528833449804414181,47288986324822977181010952640654668738752605861731088644334848522589,121585379936399117005,-41806864967042012360003229164260813899038631595772931476465786990066,210228,17,11⟩
private def box116497a0 := curve116497a0.asBox
private theorem pass116497a0 : window curve116497a0 box116497a0 qs29 0 12=true := by decide +kernel
private theorem no116497a0 {u v:ℤ} : ¬ Parameters curve116497a0 u v := by
  apply misses (b:=box116497a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116497a0
private def curve116497a1 : Chart := ⟨116497,15778828,36497583,134834738789697870706771809385635762597244509401700164425322263,15315079775929673374315648400357196964204226960710105645135262,363908222492901585876057508916864604425662961529955992038381978952,23054449067452178530277502420620673707505535368977805670539209,2618618390390021083154957784971503871454453684705366219157193,4918785459764285414314282135,306057269475584708769161556709820321753922091875170663400855525954203909193552739255591091982,369964827699552420389253185838,23019996682912112642456792085950360669547431783571427065567014205221328389339477702284826909429,210228,54,3⟩
private def box116497a1 := curve116497a1.asBox
private theorem pass116497a1 : window curve116497a1 box116497a1 qs29 0 4=true := by decide +kernel
private theorem no116497a1 {u v:ℤ} : ¬ Parameters curve116497a1 u v := by
  apply misses (b:=box116497a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116497a1
private def shape116497o0 : Shape 116497:=doubleShape curve116497a0 curve116497a1 97 1201 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no116497a0 no116497a1
private def shape116497o1 : Shape 116497:=badShape 116497 97 20118033 34297372 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic116497 : PowerfulEuclid.Cube.Primitive.SquareGoal 116497:=squareGoal (by decide +kernel) (clearNorm 116497 97 (by norm_num) (by decide) (by decide) [shape116497o0,shape116497o1] (by decide +kernel))
private def curve116593a0 : Chart := ⟨116593,39729951,2547116,151071427758601884755,1986078058769186073,951343602958152941787096,17173856924331658828,225778103297989439,120223151,13002025560136820970788387036823,-8737366,-944938267840529440941482610869,210099,10,6⟩
private def box116593a0 := curve116593a0.asBox
private theorem pass116593a0 : window curve116593a0 box116593a0 qs29 0 7=true := by decide +kernel
private theorem no116593a0 {u v:ℤ} : ¬ Parameters curve116593a0 u v := by
  apply misses (b:=box116593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116593a0
private def shape116593o0 : Shape 116593:=primeShape curve116593a0 (by
  constructor
  · change Nat.Prime 116593;norm_num
  · decide +kernel) no116593a0
theorem viaConic116593 : PowerfulEuclid.Cube.Primitive.SquareGoal 116593:=squareGoal (by decide +kernel) (clearNorm 116593 116593 (by norm_num) (by decide) (by decide) [shape116593o0] (by decide +kernel))
private def curve116657a0 : Chart := ⟨116657,27285788,29035393,269954124532792631811,99456615850996211156,399288077491968762957202,97062524347456240588,35759817392159398139,-16232262,-2330381378157118112244274702123,133175947,19119377626312298272969200397540,210012,29,13⟩
private def box116657a0 := curve116657a0.asBox
private theorem pass116657a0 : window curve116657a0 box116657a0 qs29 0 14=true := by decide +kernel
private theorem no116657a0 {u v:ℤ} : ¬ Parameters curve116657a0 u v := by
  apply misses (b:=box116657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116657a0
private def shape116657o0 : Shape 116657:=primeShape curve116657a0 (by
  constructor
  · change Nat.Prime 116657;norm_num
  · decide +kernel) no116657a0
theorem viaConic116657 : PowerfulEuclid.Cube.Primitive.SquareGoal 116657:=squareGoal (by decide +kernel) (clearNorm 116657 116657 (by norm_num) (by decide) (by decide) [shape116657o0] (by decide +kernel))
private def curve116689a0 : Chart := ⟨116689,38193220,11408463,313359733354349,1131863713344,1934480734622189962,70899557109347,256091090981,101140,44267774760925534049463,244173,106871617230566249015815,209969,17,4⟩
private def box116689a0 := curve116689a0.asBox
private theorem pass116689a0 : window curve116689a0 box116689a0 qs29 0 5=true := by decide +kernel
private theorem no116689a0 {u v:ℤ} : ¬ Parameters curve116689a0 u v := by
  apply misses (b:=box116689a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116689a0
private def shape116689o0 : Shape 116689:=primeShape curve116689a0 (by
  constructor
  · change Nat.Prime 116689;norm_num
  · decide +kernel) no116689a0
theorem viaConic116689 : PowerfulEuclid.Cube.Primitive.SquareGoal 116689:=squareGoal (by decide +kernel) (clearNorm 116689 116689 (by norm_num) (by decide) (by decide) [shape116689o0] (by decide +kernel))
private def curve116833a0 : Chart := ⟨116833,37074321,14841136,8178203558173885,88786090665261,49576178129779284408,-1667802649910411,-18106381949702,480094,-4853846807500419380507421,12511,-126488723892899613137278,209775,22,4⟩
private def box116833a0 := curve116833a0.asBox
private theorem pass116833a0 : window curve116833a0 box116833a0 qs29 0 5=true := by decide +kernel
private theorem no116833a0 {u v:ℤ} : ¬ Parameters curve116833a0 u v := by
  apply misses (b:=box116833a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116833a0
private def shape116833o0 : Shape 116833:=primeShape curve116833a0 (by
  constructor
  · change Nat.Prime 116833;norm_num
  · decide +kernel) no116833a0
theorem viaConic116833 : PowerfulEuclid.Cube.Primitive.SquareGoal 116833:=squareGoal (by decide +kernel) (clearNorm 116833 116833 (by norm_num) (by decide) (by decide) [shape116833o0] (by decide +kernel))
private def curve116849a0 : Chart := ⟨116849,32948255,22579468,726958103891660784644,43484404597934350295,3990271304596172534881055,335650984370441080349,20077612629839245399,166788065,307288238685130248572369997483381,324427096,597720411898607163085033357279255,209753,13,7⟩
private def box116849a0 := curve116849a0.asBox
private theorem pass116849a0 : window curve116849a0 box116849a0 qs29 0 8=true := by decide +kernel
private theorem no116849a0 {u v:ℤ} : ¬ Parameters curve116849a0 u v := by
  apply misses (b:=box116849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116849a0
private def shape116849o0 : Shape 116849:=primeShape curve116849a0 (by
  constructor
  · change Nat.Prime 116849;norm_num
  · decide +kernel) no116849a0
theorem viaConic116849 : PowerfulEuclid.Cube.Primitive.SquareGoal 116849:=squareGoal (by decide +kernel) (clearNorm 116849 116849 (by norm_num) (by decide) (by decide) [shape116849o0] (by decide +kernel))
private def curve116881a0 : Chart := ⟨116881,18481895,35428104,4943589403829851613516328,812798830268743752313295,12440261270050943286667636715,-836638611921197789172383,-137555696798038507770378,6091252315,-12824238970457344421051607179390775446,-19951767496,42005522184924849673447551853765084861,209710,38,5⟩
private def box116881a0 := curve116881a0.asBox
private theorem pass116881a0 : window curve116881a0 box116881a0 qs29 0 6=true := by decide +kernel
private theorem no116881a0 {u v:ℤ} : ¬ Parameters curve116881a0 u v := by
  apply misses (b:=box116881a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116881a0
private def shape116881o0 : Shape 116881:=primeShape curve116881a0 (by
  constructor
  · change Nat.Prime 116881;norm_num
  · decide +kernel) no116881a0
theorem viaConic116881 : PowerfulEuclid.Cube.Primitive.SquareGoal 116881:=squareGoal (by decide +kernel) (clearNorm 116881 116881 (by norm_num) (by decide) (by decide) [shape116881o0] (by decide +kernel))
private def curve116929a0 : Chart := ⟨116929,31078700,25155783,2943,100,15939350,206,7,0,1,1,1115699,209646,16,6⟩
private def box116929a0 := curve116929a0.asBox
private theorem pass116929a0 : window curve116929a0 box116929a0 qs29 0 7=true := by decide +kernel
private theorem no116929a0 {u v:ℤ} : ¬ Parameters curve116929a0 u v := by
  apply misses (b:=box116929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116929a0
private def shape116929o0 : Shape 116929:=primeShape curve116929a0 (by
  constructor
  · change Nat.Prime 116929;norm_num
  · decide +kernel) no116929a0
theorem viaConic116929 : PowerfulEuclid.Cube.Primitive.SquareGoal 116929:=squareGoal (by decide +kernel) (clearNorm 116929 116929 (by norm_num) (by decide) (by decide) [shape116929o0] (by decide +kernel))
private def curve116993a0 : Chart := ⟨116993,30394271,26029096,914923835582229593433,193452639168142891375,3884729643793739107799488,11214575425999977350,2371223842834195347,97906299,4661968425376262217978296531132,481694174,22936655279714937118565410152933,209560,20,7⟩
private def box116993a0 := curve116993a0.asBox
private theorem pass116993a0 : window curve116993a0 box116993a0 qs29 0 8=true := by decide +kernel
private theorem no116993a0 {u v:ℤ} : ¬ Parameters curve116993a0 u v := by
  apply misses (b:=box116993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116993a0
private def shape116993o0 : Shape 116993:=primeShape curve116993a0 (by
  constructor
  · change Nat.Prime 116993;norm_num
  · decide +kernel) no116993a0
theorem viaConic116993 : PowerfulEuclid.Cube.Primitive.SquareGoal 116993:=squareGoal (by decide +kernel) (clearNorm 116993 116993 (by norm_num) (by decide) (by decide) [shape116993o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,37,3,5,229,3,0,29,3,7,0,3,0,5,3,107,7,3,5,271,3,0,0,3,0,11,3,0,5,3,7,0]
private def accepted : List ℕ:=[116497,116593,116657,116689,116833,116849,116881,116929,116993]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7281+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7281 {b : ℕ} (lo : 116497≤b) (hi : b<117009) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7281,by omega⟩
  have eq : 16*(7281+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic116497
  · exact viaConic116593
  · exact viaConic116657
  · exact viaConic116689
  · exact viaConic116833
  · exact viaConic116849
  · exact viaConic116881
  · exact viaConic116929
  · exact viaConic116993
#print axioms conicRange7281
end PrimeQuartic191889.AllSmall
