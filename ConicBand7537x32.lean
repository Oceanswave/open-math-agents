import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve120641a0 : Chart := ⟨120641,24264889,34162180,37848380996933,115896528000,185632490909924311,15272582820692,46766579597,30260,2266668963456368594003,-68347,-5119630655827905627704,204789,13,8⟩
private def box120641a0 := curve120641a0.asBox
private theorem pass120641a0 : window curve120641a0 box120641a0 qs29 0 9=true := by decide +kernel
private theorem no120641a0 {u v:ℤ} : ¬ Parameters curve120641a0 u v := by
  apply misses (b:=box120641a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120641a0
private def shape120641o0 : Shape 120641:=primeShape curve120641a0 (by
  constructor
  · change Nat.Prime 120641;norm_num
  · decide +kernel) no120641a0
theorem viaConic120641 : PowerfulEuclid.Cube.Primitive.SquareGoal 120641:=squareGoal (by decide +kernel) (clearNorm 120641 120641 (by norm_num) (by decide) (by decide) [shape120641o0] (by decide +kernel))
private def curve120689a0 : Chart := ⟨120689,29089055,30195412,8938600872369166588788,13493615010373676983,48134032367802968492840927,-1236683459160408572143,-1866883948156952686,-812125821,5408347284230702640353776545078238,-749799389,4993284764942832884977250830868723,204728,11,9⟩
private def box120689a0 := curve120689a0.asBox
private theorem pass120689a0 : window curve120689a0 box120689a0 qs29 0 10=true := by decide +kernel
private theorem no120689a0 {u v:ℤ} : ¬ Parameters curve120689a0 u v := by
  apply misses (b:=box120689a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120689a0
private def shape120689o0 : Shape 120689:=primeShape curve120689a0 (by
  constructor
  · change Nat.Prime 120689;norm_num
  · decide +kernel) no120689a0
theorem viaConic120689 : PowerfulEuclid.Cube.Primitive.SquareGoal 120689:=squareGoal (by decide +kernel) (clearNorm 120689 120689 (by norm_num) (by decide) (by decide) [shape120689o0] (by decide +kernel))
private def curve120721a0 : Chart := ⟨120721,32893444,26026065,5209863963044489,1595885970250,29872787682532260168,1091785702773490,334435888909,-653278,-4089637407292036974497649,-63181,-395524387825884520963106,204687,12,8⟩
private def box120721a0 := curve120721a0.asBox
private theorem pass120721a0 : window curve120721a0 box120721a0 qs29 0 9=true := by decide +kernel
private theorem no120721a0 {u v:ℤ} : ¬ Parameters curve120721a0 u v := by
  apply misses (b:=box120721a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120721a0
private def shape120721o0 : Shape 120721:=primeShape curve120721a0 (by
  constructor
  · change Nat.Prime 120721;norm_num
  · decide +kernel) no120721a0
theorem viaConic120721 : PowerfulEuclid.Cube.Primitive.SquareGoal 120721:=squareGoal (by decide +kernel) (clearNorm 120721 120721 (by norm_num) (by decide) (by decide) [shape120721o0] (by decide +kernel))
private def curve120737a0 : Chart := ⟨120737,38229752,17277743,1320541156506522821519979971,1598896835864718392452324,8160458910931885234482841392956,-445601535568561758458115578,-539529481354346497492301,-69802083173,192210763541923359085590656600959217204061,517311316575,-1424496213119034545526677395882952913768538,204667,10,8⟩
private def box120737a0 := curve120737a0.asBox
private theorem pass120737a0 : window curve120737a0 box120737a0 qs29 0 9=true := by decide +kernel
private theorem no120737a0 {u v:ℤ} : ¬ Parameters curve120737a0 u v := by
  apply misses (b:=box120737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120737a0
private def shape120737o0 : Shape 120737:=primeShape curve120737a0 (by
  constructor
  · change Nat.Prime 120737;norm_num
  · decide +kernel) no120737a0
theorem viaConic120737 : PowerfulEuclid.Cube.Primitive.SquareGoal 120737:=squareGoal (by decide +kernel) (clearNorm 120737 120737 (by norm_num) (by decide) (by decide) [shape120737o0] (by decide +kernel))
private def curve120817a0 : Chart := ⟨120817,29948688,29438263,7669363,9198,41921353614,1911921,2293,14,146309990611,-13,-135859276996,204565,22,4⟩
private def box120817a0 := curve120817a0.asBox
private theorem pass120817a0 : window curve120817a0 box120817a0 qs29 0 5=true := by decide +kernel
private theorem no120817a0 {u v:ℤ} : ¬ Parameters curve120817a0 u v := by
  apply misses (b:=box120817a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120817a0
private def shape120817o0 : Shape 120817:=primeShape curve120817a0 (by
  constructor
  · change Nat.Prime 120817;norm_num
  · decide +kernel) no120817a0
theorem viaConic120817 : PowerfulEuclid.Cube.Primitive.SquareGoal 120817:=squareGoal (by decide +kernel) (clearNorm 120817 120817 (by norm_num) (by decide) (by decide) [shape120817o0] (by decide +kernel))
private def curve120833a0 : Chart := ⟨120833,26027804,32966489,317701593485707749682,7118345916900214625,1573744360733147673611236,73373129659552947463,1643980794026974068,-164970519,-59959524262589041688169926032270,-171478991,-62325067434556521679757311987109,204545,11,10⟩
private def box120833a0 := curve120833a0.asBox
private theorem pass120833a0 : window curve120833a0 box120833a0 qs29 0 11=true := by decide +kernel
private theorem no120833a0 {u v:ℤ} : ¬ Parameters curve120833a0 u v := by
  apply misses (b:=box120833a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120833a0
private def shape120833o0 : Shape 120833:=primeShape curve120833a0 (by
  constructor
  · change Nat.Prime 120833;norm_num
  · decide +kernel) no120833a0
theorem viaConic120833 : PowerfulEuclid.Cube.Primitive.SquareGoal 120833:=squareGoal (by decide +kernel) (clearNorm 120833 120833 (by norm_num) (by decide) (by decide) [shape120833o0] (by decide +kernel))
private def curve120929a0 : Chart := ⟨120929,33868420,24927383,34202065547,1929379840,190270106873590,-7590919797,-428212957,1601,-67608914309981929,-857,36190405723706754,204423,11,9⟩
private def box120929a0 := curve120929a0.asBox
private theorem pass120929a0 : window curve120929a0 box120929a0 qs29 0 10=true := by decide +kernel
private theorem no120929a0 {u v:ℤ} : ¬ Parameters curve120929a0 u v := by
  apply misses (b:=box120929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120929a0
private def shape120929o0 : Shape 120929:=primeShape curve120929a0 (by
  constructor
  · change Nat.Prime 120929;norm_num
  · decide +kernel) no120929a0
theorem viaConic120929 : PowerfulEuclid.Cube.Primitive.SquareGoal 120929:=squareGoal (by decide +kernel) (clearNorm 120929 120929 (by norm_num) (by decide) (by decide) [shape120929o0] (by decide +kernel))
private def shape120961o0 : Shape 120961:=badShape 120961 73 15626116 39059865 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve120961a0 : Chart := ⟨120961,34520409,24045580,4354058364890050555383471920595888878361847,1938107541222207609379063257060775834000200,10905985486002112009541280347010682328179487091,-436867397164147755352073119929666856176381,-194461333772068752475991053951950282638417,-9608529907389266887,10514224610164062816017944128510673657731547240624982163972531477,-13999327948778763473,15318896840984159954205675763680647467705098209289492115426420906,204382,15,15⟩
private def box120961a0 := curve120961a0.asBox
private theorem pass120961a0 : window curve120961a0 box120961a0 qs29 0 16=true := by decide +kernel
private theorem no120961a0 {u v:ℤ} : ¬ Parameters curve120961a0 u v := by
  apply misses (b:=box120961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120961a0
private def curve120961a1 : Chart := ⟨120961,34520409,24045580,12786657837223187656478554001240252729155963857606639992517728071,5691682541783287654006462911132377858154393731438831094178206000,32027844622325013754104122208829379335009611392391494056100749599363,-3176678299390454716277260300070985056019665747398592453644677683,-1414024262451755334477928237741652624340619383006302716825474169,-649507356663946989079755866881,5168065149377815259792969964079332937343910215699438595068066887628052313593142194707262968975581,-363379886549623098408965233167,2891377454610768265003527229715773933039996991047728254348602467480206867395552178878271389538546,204382,19,12⟩
private def box120961a1 := curve120961a1.asBox
private theorem pass120961a1 : window curve120961a1 box120961a1 qs29 0 13=true := by decide +kernel
private theorem no120961a1 {u v:ℤ} : ¬ Parameters curve120961a1 u v := by
  apply misses (b:=box120961a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120961a1
private def shape120961o1 : Shape 120961:=doubleShape curve120961a0 curve120961a1 73 1657 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no120961a0 no120961a1
theorem viaConic120961 : PowerfulEuclid.Cube.Primitive.SquareGoal 120961:=squareGoal (by decide +kernel) (clearNorm 120961 73 (by norm_num) (by decide) (by decide) [shape120961o0,shape120961o1] (by decide +kernel))
private def curve120977a0 : Chart := ⟨120977,42028103,2046832,2736,169,17649827,599,37,0,1,1,3864125,204362,12,5⟩
private def box120977a0 := curve120977a0.asBox
private theorem pass120977a0 : window curve120977a0 box120977a0 qs29 0 6=true := by decide +kernel
private theorem no120977a0 {u v:ℤ} : ¬ Parameters curve120977a0 u v := by
  apply misses (b:=box120977a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass120977a0
private def shape120977o0 : Shape 120977:=primeShape curve120977a0 (by
  constructor
  · change Nat.Prime 120977;norm_num
  · decide +kernel) no120977a0
theorem viaConic120977 : PowerfulEuclid.Cube.Primitive.SquareGoal 120977:=squareGoal (by decide +kernel) (clearNorm 120977 120977 (by norm_num) (by decide) (by decide) [shape120977o0] (by decide +kernel))
private def shape121057o0 : Shape 121057:=badShape 121057 17 7374743 41469012 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape121057o1 : Shape 121057:=badShape 121057 17 11515348 40514967 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic121057 : PowerfulEuclid.Cube.Primitive.SquareGoal 121057:=squareGoal (by decide +kernel) (clearNorm 121057 17 (by norm_num) (by decide) (by decide) [shape121057o0,shape121057o1] (by decide +kernel))
private def shape121073o0 : Shape 121073:=badShape 121073 41 8969641 41162056 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape121073o1 : Shape 121073:=badShape 121073 41 18300976 37945271 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic121073 : PowerfulEuclid.Cube.Primitive.SquareGoal 121073:=squareGoal (by decide +kernel) (clearNorm 121073 41 (by norm_num) (by decide) (by decide) [shape121073o0,shape121073o1] (by decide +kernel))
private def ws : Array ℕ:=#[11,3,5,0,3,7,0,3,0,0,3,11,5,3,0,0,3,5,109,3,13,0,3,0,0,3,7,5,3,0,0,3]
private def accepted : List ℕ:=[120641,120689,120721,120737,120817,120833,120929,120961,120977,121057,121073]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7537+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7537 {b : ℕ} (lo : 120593≤b) (hi : b<121105) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7537,by omega⟩
  have eq : 16*(7537+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic120641
  · exact viaConic120689
  · exact viaConic120721
  · exact viaConic120737
  · exact viaConic120817
  · exact viaConic120833
  · exact viaConic120929
  · exact viaConic120961
  · exact viaConic120977
  · exact viaConic121057
  · exact viaConic121073
#print axioms conicRange7537
end PrimeQuartic191889.AllSmall
