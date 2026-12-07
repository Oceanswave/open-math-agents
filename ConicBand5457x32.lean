import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve87313a0 : Chart := ⟨87313,23420889,10821176,16373914227,953125,79239644351784,3704915372,215663,1168,20941661799209657,-1415,-25370249525583617,260987,12,11⟩
private def box87313a0 := curve87313a0.asBox
private theorem pass87313a0 : window curve87313a0 box87313a0 qs29 0 12=true := by decide +kernel
private theorem no87313a0 {u v:ℤ} : ¬ Parameters curve87313a0 u v := by
  apply misses (b:=box87313a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87313a0
private def shape87313o0 : Shape 87313:=primeShape curve87313a0 (by
  constructor
  · change Nat.Prime 87313;norm_num
  · decide +kernel) no87313a0
theorem viaConic87313 : PowerfulEuclid.Cube.Primitive.SquareGoal 87313:=squareGoal (by decide +kernel) (clearNorm 87313 87313 (by norm_num) (by decide) (by decide) [shape87313o0] (by decide +kernel))
private def curve87473a0 : Chart := ⟨87473,11918401,22962004,159259906161195073,3478651594000000,526030784882016856673,72135368398597874,1575624526675137,442293,105381172346903307167427212,-8907725,-2122363463685428577522073743,260629,29,7⟩
private def box87473a0 := curve87473a0.asBox
private theorem pass87473a0 : window curve87473a0 box87473a0 qs29 0 8=true := by decide +kernel
private theorem no87473a0 {u v:ℤ} : ¬ Parameters curve87473a0 u v := by
  apply misses (b:=box87473a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87473a0
private def shape87473o0 : Shape 87473:=primeShape curve87473a0 (by
  constructor
  · change Nat.Prime 87473;norm_num
  · decide +kernel) no87473a0
theorem viaConic87473 : PowerfulEuclid.Cube.Primitive.SquareGoal 87473:=squareGoal (by decide +kernel) (clearNorm 87473 87473 (by norm_num) (by decide) (by decide) [shape87473o0] (by decide +kernel))
private def curve87553a0 : Chart := ⟨87553,17418456,19176479,19651972652,2408299479,69360077228292,5593019613,685410389,1103,21773350895645553,-1364,-26925521869139197,260450,18,11⟩
private def box87553a0 := curve87553a0.asBox
private theorem pass87553a0 : window curve87553a0 box87553a0 qs29 0 12=true := by decide +kernel
private theorem no87553a0 {u v:ℤ} : ¬ Parameters curve87553a0 u v := by
  apply misses (b:=box87553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87553a0
private def shape87553o0 : Shape 87553:=primeShape curve87553a0 (by
  constructor
  · change Nat.Prime 87553;norm_num
  · decide +kernel) no87553a0
theorem viaConic87553 : PowerfulEuclid.Cube.Primitive.SquareGoal 87553:=squareGoal (by decide +kernel) (clearNorm 87553 87553 (by norm_num) (by decide) (by decide) [shape87553o0] (by decide +kernel))
private def shape87601o0 : Shape 87601:=badShape 87601 17 3684951 25664480 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape87601o1 : Shape 87601:=badShape 87601 17 6251976 25162615 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic87601 : PowerfulEuclid.Cube.Primitive.SquareGoal 87601:=squareGoal (by decide +kernel) (clearNorm 87601 17 (by norm_num) (by decide) (by decide) [shape87601o0,shape87601o1] (by decide +kernel))
private def curve87617a0 : Chart := ⟨87617,25933448,262847,433832538917982070879964545156722350132862828644,180942942890679308819760339500416830678714541267,1997652403076002524583191382610135028731569876161812,-132890687177393024710864671749335294650757266079,-55426068502409143964737931384589519894644531643,1462010002741436308892,-894628420558326734961136446870113342480707787889434981386051957814034887,10163192270347234076385,-6219027661645455634758407153551106978834796929026321099540281514556926838,260307,14,10⟩
private def box87617a0 := curve87617a0.asBox
private theorem pass87617a0 : window curve87617a0 box87617a0 qs29 0 11=true := by decide +kernel
private theorem no87617a0 {u v:ℤ} : ¬ Parameters curve87617a0 u v := by
  apply misses (b:=box87617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87617a0
private def curve87617a1 : Chart := ⟨87617,25933448,262847,28532096720682632414326630906528733669315799727149588514558177431122,11900171343405291665405324008111014018986891213721946612149095433427,131380674490338602384599004694699670732618903550656304295313274294875102,12287466641355491110834908586799822320504086775968243259354181503629,5124858500234632853874561724717867655453878651139927402133515798972,-19559031803954176024555593397012,-1106642905701280285387834995136679978895313660746624225266955374146710827516156859309390863456338970897,61619280993232393988689538180865,3486396507202802508005506371026367960771973721601813811369479893506366073585374201589779177613220413492,260307,14,12⟩
private def box87617a1 := curve87617a1.asBox
private theorem pass87617a1 : window curve87617a1 box87617a1 qs29 0 13=true := by decide +kernel
private theorem no87617a1 {u v:ℤ} : ¬ Parameters curve87617a1 u v := by
  apply misses (b:=box87617a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87617a1
private def shape87617o0 : Shape 87617:=doubleShape curve87617a0 curve87617a1 41 2137 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no87617a0 no87617a1
private def curve87617a2 : Chart := ⟨87617,20586337,15773888,8952627476465598330449259277433510046670481,3097754518568593995779344589220417124038016,24031675167168706804142244710196151395153102017,-4103357848848961272427211051807836324991594,-1419828463877290648740535809128225622021263,11116431637185222665,-122444230396726242344392549602393865686104540929630189404849573882,45669464384847101227,-503035740401425755857965472284302104162258087752260199803937833671,260307,33,8⟩
private def box87617a2 := curve87617a2.asBox
private theorem pass87617a2 : window curve87617a2 box87617a2 qs29 0 9=true := by decide +kernel
private theorem no87617a2 {u v:ℤ} : ¬ Parameters curve87617a2 u v := by
  apply misses (b:=box87617a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87617a2
private def curve87617a3 : Chart := ⟨87617,20586337,15773888,13975782815821952733416631914415805505473109989888887190782713,4835847853810937856735274696752632837059068601255595015354368,37515408043217711415585615043599249423040890187246290072724976809,-6960571442146231147687070632985344203821604247520232725002303,-2408470775010459216102032018594242677309777508752789464475831,32354369928507767878462820629,-604520974170886881333773305529375140094758783898434109482712358837946794432020901996249453653,18719886048392089049376325146,-349769251428717798055571476387838339181196929060921429334819410073425451117428910788845835991,260307,18,15⟩
private def box87617a3 := curve87617a3.asBox
private theorem pass87617a3 : window curve87617a3 box87617a3 qs29 0 16=true := by decide +kernel
private theorem no87617a3 {u v:ℤ} : ¬ Parameters curve87617a3 u v := by
  apply misses (b:=box87617a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87617a3
private def shape87617o1 : Shape 87617:=doubleShape curve87617a2 curve87617a3 41 2137 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no87617a2 no87617a3
theorem viaConic87617 : PowerfulEuclid.Cube.Primitive.SquareGoal 87617:=squareGoal (by decide +kernel) (clearNorm 87617 41 (by norm_num) (by decide) (by decide) [shape87617o0,shape87617o1] (by decide +kernel))
private def curve87649a0 : Chart := ⟨87649,25509132,4757545,2683446917,137699172,13404805108590,128209765,6578993,130,83259146008889,1129,723073660338736,260236,18,6⟩
private def box87649a0 := curve87649a0.asBox
private theorem pass87649a0 : window curve87649a0 box87649a0 qs29 0 7=true := by decide +kernel
private theorem no87649a0 {u v:ℤ} : ¬ Parameters curve87649a0 u v := by
  apply misses (b:=box87649a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87649a0
private def shape87649o0 : Shape 87649:=primeShape curve87649a0 (by
  constructor
  · change Nat.Prime 87649;norm_num
  · decide +kernel) no87649a0
theorem viaConic87649 : PowerfulEuclid.Cube.Primitive.SquareGoal 87649:=squareGoal (by decide +kernel) (clearNorm 87649 87649 (by norm_num) (by decide) (by decide) [shape87649o0] (by decide +kernel))
private def curve87697a0 : Chart := ⟨87697,25862408,2364903,2697614802738,2118528613123,6715545974424326,985366257395,773841620597,5179,12704131717137134432,-18484,-45341411596748946291,260129,22,17⟩
private def box87697a0 := curve87697a0.asBox
private theorem pass87697a0 : window curve87697a0 box87697a0 qs29 0 18=true := by decide +kernel
private theorem no87697a0 {u v:ℤ} : ¬ Parameters curve87697a0 u v := by
  apply misses (b:=box87697a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87697a0
private def shape87697o0 : Shape 87697:=primeShape curve87697a0 (by
  constructor
  · change Nat.Prime 87697;norm_num
  · decide +kernel) no87697a0
theorem viaConic87697 : PowerfulEuclid.Cube.Primitive.SquareGoal 87697:=squareGoal (by decide +kernel) (clearNorm 87697 87697 (by norm_num) (by decide) (by decide) [shape87697o0] (by decide +kernel))
private def curve87793a0 : Chart := ⟨87793,17723836,19040481,129631366950958765,453747321462204,543684592505403658898,-57674344747103779,-201876907276511,-1704747,412362846619951707024039985,4075216,-985757810602495922087957997,259916,13,12⟩
private def box87793a0 := curve87793a0.asBox
private theorem pass87793a0 : window curve87793a0 box87793a0 qs29 0 13=true := by decide +kernel
private theorem no87793a0 {u v:ℤ} : ¬ Parameters curve87793a0 u v := by
  apply misses (b:=box87793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass87793a0
private def shape87793o0 : Shape 87793:=primeShape curve87793a0 (by
  constructor
  · change Nat.Prime 87793;norm_num
  · decide +kernel) no87793a0
theorem viaConic87793 : PowerfulEuclid.Cube.Primitive.SquareGoal 87793:=squareGoal (by decide +kernel) (clearNorm 87793 87793 (by norm_num) (by decide) (by decide) [shape87793o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,11,3,199,23,3,7,5,3,19,0,3,5,7,3,0,67,3,0,0,3,0,5,3,0,239,3,5,19,3,0,277]
private def accepted : List ℕ:=[87313,87473,87553,87601,87617,87649,87697,87793]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5457+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5457 {b : ℕ} (lo : 87313≤b) (hi : b<87825) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5457,by omega⟩
  have eq : 16*(5457+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic87313
  · exact viaConic87473
  · exact viaConic87553
  · exact viaConic87601
  · exact viaConic87617
  · exact viaConic87649
  · exact viaConic87697
  · exact viaConic87793
#print axioms conicRange5457
end PrimeQuartic191889.AllSmall
