import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve118033a0 : Chart := ⟨118033,33325164,23105071,41693607863053,6657554713500,208870924353538026,-13245081637396,-2114949034283,-19313,1281483123762705520523,-81801,5427774090349146910594,208173,12,9⟩
private def box118033a0 := curve118033a0.asBox
private theorem pass118033a0 : window curve118033a0 box118033a0 qs29 0 10=true := by decide +kernel
private theorem no118033a0 {u v:ℤ} : ¬ Parameters curve118033a0 u v := by
  apply misses (b:=box118033a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118033a0
private def shape118033o0 : Shape 118033:=primeShape curve118033a0 (by
  constructor
  · change Nat.Prime 118033;norm_num
  · decide +kernel) no118033a0
theorem viaConic118033 : PowerfulEuclid.Cube.Primitive.SquareGoal 118033:=squareGoal (by decide +kernel) (clearNorm 118033 118033 (by norm_num) (by decide) (by decide) [shape118033o0] (by decide +kernel))
private def shape118049o0 : Shape 118049:=badShape 118049 97 7050940 39942007 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape118049o1 : Shape 118049:=badShape 118049 97 17916068 36388105 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic118049 : PowerfulEuclid.Cube.Primitive.SquareGoal 118049:=squareGoal (by decide +kernel) (clearNorm 118049 97 (by norm_num) (by decide) (by decide) [shape118049o0,shape118049o1] (by decide +kernel))
private def curve118081a0 : Chart := ⟨118081,37981305,14277196,96031142394012287,795009045188205,589965116089715645940,-32601542708625815,-269897042712502,-1744588,349417997222518711428618051,-3049531,610780891813989726274412660,208110,10,8⟩
private def box118081a0 := curve118081a0.asBox
private theorem pass118081a0 : window curve118081a0 box118081a0 qs29 0 9=true := by decide +kernel
private theorem no118081a0 {u v:ℤ} : ¬ Parameters curve118081a0 u v := by
  apply misses (b:=box118081a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118081a0
private def shape118081o0 : Shape 118081:=primeShape curve118081a0 (by
  constructor
  · change Nat.Prime 118081;norm_num
  · decide +kernel) no118081a0
theorem viaConic118081 : PowerfulEuclid.Cube.Primitive.SquareGoal 118081:=squareGoal (by decide +kernel) (clearNorm 118081 118081 (by norm_num) (by decide) (by decide) [shape118081o0] (by decide +kernel))
private def curve118273a0 : Chart := ⟨118273,39960999,7588196,4328344606543253370590587,28830360378992165618625,27326268894965920828708142916,36263760129541077527822,241546680837633803773,13939312847,3191337282428789815901446671550648624,19061215278,4363971713151883561130282926496934193,207856,9,8⟩
private def box118273a0 := curve118273a0.asBox
private theorem pass118273a0 : window curve118273a0 box118273a0 qs29 0 9=true := by decide +kernel
private theorem no118273a0 {u v:ℤ} : ¬ Parameters curve118273a0 u v := by
  apply misses (b:=box118273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118273a0
private def shape118273o0 : Shape 118273:=primeShape curve118273a0 (by
  constructor
  · change Nat.Prime 118273;norm_num
  · decide +kernel) no118273a0
theorem viaConic118273 : PowerfulEuclid.Cube.Primitive.SquareGoal 118273:=squareGoal (by decide +kernel) (clearNorm 118273 118273 (by norm_num) (by decide) (by decide) [shape118273o0] (by decide +kernel))
private def curve118337a0 : Chart := ⟨118337,40706552,355007,151381391731693444068890102778968229364027019,124528943723174516410387058184796075946640748,536847031319336529650273313917292327279725279936,51016674386636322861896503188540796619213487,41967196238339698479021545037850677548580383,-15795161028646336701,-2857684406350882558219876195164797867931073108770052109279254482317,-285912124539699119507,-51727653703684431876520907748488385554188221433043916603587222627118,207772,98,2⟩
private def box118337a0 := curve118337a0.asBox
private theorem pass118337a0 : window curve118337a0 box118337a0 qs29 0 3=true := by decide +kernel
private theorem no118337a0 {u v:ℤ} : ¬ Parameters curve118337a0 u v := by
  apply misses (b:=box118337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118337a0
private def curve118337a1 : Chart := ⟨118337,40706552,355007,1805493049302926113829951270815093030888906650257787002647371,1485229720621889292192879034256622248175232836430296954405602,6402858199530707800475171639741480138223252121675596797085869006,-139105911761970981481693853291068623640854304994630147488931,-114430922092362610889376647527097131614426254501939051451791,8928461500651677084437488018,-4404537181197765704597331567708627903643036383521404966773929027893631372946181922064686871,-11348027785808804382877675501,5598143679312729502299403395086895341993601945823472125591222592562765755452511189545460854,207772,17,12⟩
private def box118337a1 := curve118337a1.asBox
private theorem pass118337a1 : window curve118337a1 box118337a1 qs29 0 13=true := by decide +kernel
private theorem no118337a1 {u v:ℤ} : ¬ Parameters curve118337a1 u v := by
  apply misses (b:=box118337a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118337a1
private def shape118337o0 : Shape 118337:=doubleShape curve118337a0 curve118337a1 17 6961 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no118337a0 no118337a1
private def curve118337a2 : Chart := ⟨118337,40463647,4454512,89769747617003640966122644479575613042267619,21398534035465883901858157096946925144248301,538923696089256323986441948414733488190181488608,-43601212532956657832116484801460386388577767,-10393278973609714378800183841625041264078814,-82858016054450712454,21688542750350916065347127802427411278142682825878581167940037236589,-39744787365131856435,10403417326644602818941546288859898960142372731594131711977072002441,207772,12,7⟩
private def box118337a2 := curve118337a2.asBox
private theorem pass118337a2 : window curve118337a2 box118337a2 qs29 0 8=true := by decide +kernel
private theorem no118337a2 {u v:ℤ} : ¬ Parameters curve118337a2 u v := by
  apply misses (b:=box118337a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118337a2
private def curve118337a3 : Chart := ⟨118337,40463647,4454512,224378240403127185351877336841248511451896103432778450661236781,53485339323542030802656608679084076550076755072779708005851869,1347032311600042296303987461678203900531084554203437431379210689008,111229934223599370712798152154672527344330665459725473980618768,26514027225616654180476903300600281694450628994100458627088053,86136701876095754494088297043,57518452715517562600139815496975289935972899935594873144742198696798967271610908538398616211837,-126522976499543072992487464525,-84486701750941997517529443654112624330712927134232233995351340343843923921432349072278540584382,207772,11,8⟩
private def box118337a3 := curve118337a3.asBox
private theorem pass118337a3 : window curve118337a3 box118337a3 qs29 0 9=true := by decide +kernel
private theorem no118337a3 {u v:ℤ} : ¬ Parameters curve118337a3 u v := by
  apply misses (b:=box118337a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118337a3
private def shape118337o1 : Shape 118337:=doubleShape curve118337a2 curve118337a3 17 6961 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no118337a2 no118337a3
theorem viaConic118337 : PowerfulEuclid.Cube.Primitive.SquareGoal 118337:=squareGoal (by decide +kernel) (clearNorm 118337 17 (by norm_num) (by decide) (by decide) [shape118337o0,shape118337o1] (by decide +kernel))
private def curve118369a0 : Chart := ⟨118369,39296015,10691928,87680251175320759835447569,239824350762603578970119,549225842884226961572028301128,31087722869700255695897279,85031610356656035368858,-41595483520,-8099985987912554960116176647483073174327,170992132217,33297698639205311528362405221704066597998,207730,14,5⟩
private def box118369a0 := curve118369a0.asBox
private theorem pass118369a0 : window curve118369a0 box118369a0 qs29 0 6=true := by decide +kernel
private theorem no118369a0 {u v:ℤ} : ¬ Parameters curve118369a0 u v := by
  apply misses (b:=box118369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118369a0
private def shape118369o0 : Shape 118369:=primeShape curve118369a0 (by
  constructor
  · change Nat.Prime 118369;norm_num
  · decide +kernel) no118369a0
theorem viaConic118369 : PowerfulEuclid.Cube.Primitive.SquareGoal 118369:=squareGoal (by decide +kernel) (clearNorm 118369 118369 (by norm_num) (by decide) (by decide) [shape118369o0] (by decide +kernel))
private def curve118529a0 : Chart := ⟨118529,36966017,17284160,885626015968339841,41801135101270111,5258266453246309904200,80639746475718126,3806158441809107,8988458,4303547202537585315278181211,6869909,3289215754096840658953673100,207519,10,9⟩
private def box118529a0 := curve118529a0.asBox
private theorem pass118529a0 : window curve118529a0 box118529a0 qs29 0 10=true := by decide +kernel
private theorem no118529a0 {u v:ℤ} : ¬ Parameters curve118529a0 u v := by
  apply misses (b:=box118529a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118529a0
private def shape118529o0 : Shape 118529:=primeShape curve118529a0 (by
  constructor
  · change Nat.Prime 118529;norm_num
  · decide +kernel) no118529a0
theorem viaConic118529 : PowerfulEuclid.Cube.Primitive.SquareGoal 118529:=squareGoal (by decide +kernel) (clearNorm 118529 118529 (by norm_num) (by decide) (by decide) [shape118529o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,0,3,0,7,3,11,5,3,59,181,3,5,317,3,0,23,3,7,0,3,0,5,3,13,7,3,5,11,3,31,0]
private def accepted : List ℕ:=[118033,118049,118081,118273,118337,118369,118529]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7377+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7377 {b : ℕ} (lo : 118033≤b) (hi : b<118545) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7377,by omega⟩
  have eq : 16*(7377+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic118033
  · exact viaConic118049
  · exact viaConic118081
  · exact viaConic118273
  · exact viaConic118337
  · exact viaConic118369
  · exact viaConic118529
#print axioms conicRange7377
end PrimeQuartic191889.AllSmall
