import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve99089a0 : Chart := ⟨99089,25314212,18223855,2124732993030641421,14501189714006464,10637313807632921136910,-662277999329719645,-4520012134792699,-3989040,13226237868761120118079299743,-21451393,71125189628150434884865898550,237360,14,9⟩
private def box99089a0 := curve99089a0.asBox
private theorem pass99089a0 : window curve99089a0 box99089a0 qs29 0 10=true := by decide +kernel
private theorem no99089a0 {u v:ℤ} : ¬ Parameters curve99089a0 u v := by
  apply misses (b:=box99089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass99089a0
private def shape99089o0 : Shape 99089:=primeShape curve99089a0 (by
  constructor
  · change Nat.Prime 99089;norm_num
  · decide +kernel) no99089a0
theorem viaConic99089 : PowerfulEuclid.Cube.Primitive.SquareGoal 99089:=squareGoal (by decide +kernel) (clearNorm 99089 99089 (by norm_num) (by decide) (by decide) [shape99089o0] (by decide +kernel))
private def curve99137a0 : Chart := ⟨99137,27662393,14461148,79008916613651033732631,488158762648280712901,414195455630793773634003548,-2794829645650363423375,-17267931774142174854,1619853603,-23733420311492943752798021318747045,-2826718510,41415902261697824454833176151583917,237274,12,10⟩
private def box99137a0 := curve99137a0.asBox
private theorem pass99137a0 : window curve99137a0 box99137a0 qs29 0 11=true := by decide +kernel
private theorem no99137a0 {u v:ℤ} : ¬ Parameters curve99137a0 u v := by
  apply misses (b:=box99137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass99137a0
private def shape99137o0 : Shape 99137:=primeShape curve99137a0 (by
  constructor
  · change Nat.Prime 99137;norm_num
  · decide +kernel) no99137a0
theorem viaConic99137 : PowerfulEuclid.Cube.Primitive.SquareGoal 99137:=squareGoal (by decide +kernel) (clearNorm 99137 99137 (by norm_num) (by decide) (by decide) [shape99137o0] (by decide +kernel))
private def curve99233a0 : Chart := ⟨99233,24999676,18766519,4546708005235043,31772769750,22733273457860476868,-2015204956329308,-14082418093,644362,-6492531349514146237786295,107199,-1080127115094569454040513,237102,15,8⟩
private def box99233a0 := curve99233a0.asBox
private theorem pass99233a0 : window curve99233a0 box99233a0 qs29 0 9=true := by decide +kernel
private theorem no99233a0 {u v:ℤ} : ¬ Parameters curve99233a0 u v := by
  apply misses (b:=box99233a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass99233a0
private def shape99233o0 : Shape 99233:=primeShape curve99233a0 (by
  constructor
  · change Nat.Prime 99233;norm_num
  · decide +kernel) no99233a0
theorem viaConic99233 : PowerfulEuclid.Cube.Primitive.SquareGoal 99233:=squareGoal (by decide +kernel) (clearNorm 99233 99233 (by norm_num) (by decide) (by decide) [shape99233o0] (by decide +kernel))
private def curve99377a0 : Chart := ⟨99377,25792063,17781892,57905185518071023284069701,14751297953240954340609,294024956329363569755839835848,-4077521710956288898661356,-1038745271791830606703,-4332484666,89701571832137895581166383880222857997,184009815779,-3809816071007054241150582398794669687007,236844,21,5⟩
private def box99377a0 := curve99377a0.asBox
private theorem pass99377a0 : window curve99377a0 box99377a0 qs29 0 6=true := by decide +kernel
private theorem no99377a0 {u v:ℤ} : ¬ Parameters curve99377a0 u v := by
  apply misses (b:=box99377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass99377a0
private def shape99377o0 : Shape 99377:=primeShape curve99377a0 (by
  constructor
  · change Nat.Prime 99377;norm_num
  · decide +kernel) no99377a0
theorem viaConic99377 : PowerfulEuclid.Cube.Primitive.SquareGoal 99377:=squareGoal (by decide +kernel) (clearNorm 99377 99377 (by norm_num) (by decide) (by decide) [shape99377o0] (by decide +kernel))
private def curve99409a0 : Chart := ⟨99409,25277327,18531900,818248123627838407,718600843493,4113867614089714674120,-181028295079637321,-158982442836,-6841693,6226949414010535253903017919,-12139353,11048601135686303545931301256,236787,13,10⟩
private def box99409a0 := curve99409a0.asBox
private theorem pass99409a0 : window curve99409a0 box99409a0 qs29 0 11=true := by decide +kernel
private theorem no99409a0 {u v:ℤ} : ¬ Parameters curve99409a0 u v := by
  apply misses (b:=box99409a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass99409a0
private def shape99409o0 : Shape 99409:=primeShape curve99409a0 (by
  constructor
  · change Nat.Prime 99409;norm_num
  · decide +kernel) no99409a0
theorem viaConic99409 : PowerfulEuclid.Cube.Primitive.SquareGoal 99409:=squareGoal (by decide +kernel) (clearNorm 99409 99409 (by norm_num) (by decide) (by decide) [shape99409o0] (by decide +kernel))
private def shape99553o0 : Shape 99553:=badShape 99553 113 13621681 28303704 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve99553a0 : Chart := ⟨99553,20778831,23556104,29387146915066134641481975084611519352523568672972,9035728610528578177411982422472842408387326608469,61141708492932736253710316545238869207785029038515963,-14664431529193972386172533506962380400018066422633,-4508903974531245517201682836236182764502817493933,389372338686537264229,-11879836778156355245169426464658733551102968733245519560819358596647830119,-60943787651255526884482,1859408535238533760842269781160934997402857859136396225710506785596145143971,236530,24,12⟩
private def box99553a0 := curve99553a0.asBox
private theorem pass99553a0 : window curve99553a0 box99553a0 qs29 0 13=true := by decide +kernel
private theorem no99553a0 {u v:ℤ} : ¬ Parameters curve99553a0 u v := by
  apply misses (b:=box99553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass99553a0
private def curve99553a1 : Chart := ⟨99553,20778831,23556104,6389244085075107084825928393383153603508695133678410576029079337473095855,1964514477911633221463095807851268112131971322386021226609043801052981129,13293202653149703544582023063031645833891656359994077402702015853023519551912,2927412515035248978615255805463024476259580510621214691550049899381927186,900097756797289356781663630012200750293465487752091431655775073715105869,13510901683958709229559289368926681,82290254384615935466688955759253457415240448099524957563402690731869022644309177041664790914810134484209622858,-15357239832489676671022871927001924,-93535664903961584453435496844728320843545338600124741394757879596208598428880671726853556159952225901585948753,236530,24,12⟩
private def box99553a1 := curve99553a1.asBox
private theorem pass99553a1 : window curve99553a1 box99553a1 qs29 0 13=true := by decide +kernel
private theorem no99553a1 {u v:ℤ} : ¬ Parameters curve99553a1 u v := by
  apply misses (b:=box99553a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass99553a1
private def shape99553o1 : Shape 99553:=doubleShape curve99553a0 curve99553a1 113 881 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no99553a0 no99553a1
theorem viaConic99553 : PowerfulEuclid.Cube.Primitive.SquareGoal 99553:=squareGoal (by decide +kernel) (clearNorm 99553 113 (by norm_num) (by decide) (by decide) [shape99553o0,shape99553o1] (by decide +kernel))
private def shape99569o0 : Shape 99569:=badShape 99569 17 11692280 29161897 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape99569o1 : Shape 99569:=badShape 99569 17 14570935 27835472 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic99569 : PowerfulEuclid.Cube.Primitive.SquareGoal 99569:=squareGoal (by decide +kernel) (clearNorm 99569 17 (by norm_num) (by decide) (by decide) [shape99569o0,shape99569o1] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,11,0,3,7,5,3,47,0,3,5,7,3,19,71,3,67,0,3,0,5,3,271,11,3,5,23,3,0,0,3]
private def accepted : List ℕ:=[99089,99137,99233,99377,99409,99553,99569]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6193+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6193 {b : ℕ} (lo : 99089≤b) (hi : b<99601) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6193,by omega⟩
  have eq : 16*(6193+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic99089
  · exact viaConic99137
  · exact viaConic99233
  · exact viaConic99377
  · exact viaConic99409
  · exact viaConic99553
  · exact viaConic99569
#print axioms conicRange6193
end PrimeQuartic191889.AllSmall
