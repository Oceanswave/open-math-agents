import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve96017a0 : Chart := ⟨96017,27146257,12177308,103352184053271873809,5835934673359815861,523787426449529305799956,-15311684626860513762,-864597028500017209,58228351,-4518485333884724482472808926255,-128929439,10004847625300005802925529998544,243034,23,5⟩
private def box96017a0 := curve96017a0.asBox
private theorem pass96017a0 : window curve96017a0 box96017a0 qs29 0 6=true := by decide +kernel
private theorem no96017a0 {u v:ℤ} : ¬ Parameters curve96017a0 u v := by
  apply misses (b:=box96017a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass96017a0
private def shape96017o0 : Shape 96017:=primeShape curve96017a0 (by
  constructor
  · change Nat.Prime 96017;norm_num
  · decide +kernel) no96017a0
theorem viaConic96017 : PowerfulEuclid.Cube.Primitive.SquareGoal 96017:=squareGoal (by decide +kernel) (clearNorm 96017 96017 (by norm_num) (by decide) (by decide) [shape96017o0] (by decide +kernel))
private def curve96097a0 : Chart := ⟨96097,25464087,15459652,2177810453,423639513,9363554593668,-652517157,-126931180,-113,317023201736291,-529,1484117466535380,242882,13,12⟩
private def box96097a0 := curve96097a0.asBox
private theorem pass96097a0 : window curve96097a0 box96097a0 qs29 0 13=true := by decide +kernel
private theorem no96097a0 {u v:ℤ} : ¬ Parameters curve96097a0 u v := by
  apply misses (b:=box96097a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass96097a0
private def shape96097o0 : Shape 96097:=primeShape curve96097a0 (by
  constructor
  · change Nat.Prime 96097;norm_num
  · decide +kernel) no96097a0
theorem viaConic96097 : PowerfulEuclid.Cube.Primitive.SquareGoal 96097:=squareGoal (by decide +kernel) (clearNorm 96097 96097 (by norm_num) (by decide) (by decide) [shape96097o0] (by decide +kernel))
private def curve96289a0 : Chart := ⟨96289,25700535,15239188,2553418211396,23861835585,12872233893563205,1231178891427,11505435401,869,5393527635215292648,-164829,-1023026198601727815739,242519,97,1⟩
private def box96289a0 := curve96289a0.asBox
private theorem pass96289a0 : window curve96289a0 box96289a0 qs29 0 2=true := by decide +kernel
private theorem no96289a0 {u v:ℤ} : ¬ Parameters curve96289a0 u v := by
  apply misses (b:=box96289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass96289a0
private def shape96289o0 : Shape 96289:=primeShape curve96289a0 (by
  constructor
  · change Nat.Prime 96289;norm_num
  · decide +kernel) no96289a0
theorem viaConic96289 : PowerfulEuclid.Cube.Primitive.SquareGoal 96289:=squareGoal (by decide +kernel) (clearNorm 96289 96289 (by norm_num) (by decide) (by decide) [shape96289o0] (by decide +kernel))
private def curve96337a0 : Chart := ⟨96337,6236487,29243672,19818912332277,2898565667,49459734484081728,9068623869997,1326309000,17410,394014427560247802539,34481,780356776375927885086,242428,32,7⟩
private def box96337a0 := curve96337a0.asBox
private theorem pass96337a0 : window curve96337a0 box96337a0 qs29 0 8=true := by decide +kernel
private theorem no96337a0 {u v:ℤ} : ¬ Parameters curve96337a0 u v := by
  apply misses (b:=box96337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass96337a0
private def shape96337o0 : Shape 96337:=primeShape curve96337a0 (by
  constructor
  · change Nat.Prime 96337;norm_num
  · decide +kernel) no96337a0
theorem viaConic96337 : PowerfulEuclid.Cube.Primitive.SquareGoal 96337:=squareGoal (by decide +kernel) (clearNorm 96337 96337 (by norm_num) (by decide) (by decide) [shape96337o0] (by decide +kernel))
private def curve96353a0 : Chart := ⟨96353,27764404,11120681,184038835402441656817,26022414442534074,969681370862861179551116,66760323913289683198,9439664261026909,-131820091,-46368133915974087536793006723353,-109882706,-38651589360969333304615076776409,242398,11,10⟩
private def box96353a0 := curve96353a0.asBox
private theorem pass96353a0 : window curve96353a0 box96353a0 qs29 0 11=true := by decide +kernel
private theorem no96353a0 {u v:ℤ} : ¬ Parameters curve96353a0 u v := by
  apply misses (b:=box96353a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass96353a0
private def shape96353o0 : Shape 96353:=primeShape curve96353a0 (by
  constructor
  · change Nat.Prime 96353;norm_num
  · decide +kernel) no96353a0
theorem viaConic96353 : PowerfulEuclid.Cube.Primitive.SquareGoal 96353:=squareGoal (by decide +kernel) (clearNorm 96353 96353 (by norm_num) (by decide) (by decide) [shape96353o0] (by decide +kernel))
private def curve96401a0 : Chart := ⟨96401,22425145,19823776,18401148985704715,385048588491,87137388050876411800,-4986375726469361,-104341143950,753674,-17796234889676670400444041,-1704829,40255518076426396986122135,242307,24,5⟩
private def box96401a0 := curve96401a0.asBox
private theorem pass96401a0 : window curve96401a0 box96401a0 qs29 0 6=true := by decide +kernel
private theorem no96401a0 {u v:ℤ} : ¬ Parameters curve96401a0 u v := by
  apply misses (b:=box96401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass96401a0
private def shape96401o0 : Shape 96401:=primeShape curve96401a0 (by
  constructor
  · change Nat.Prime 96401;norm_num
  · decide +kernel) no96401a0
theorem viaConic96401 : PowerfulEuclid.Cube.Primitive.SquareGoal 96401:=squareGoal (by decide +kernel) (clearNorm 96401 96401 (by norm_num) (by decide) (by decide) [shape96401o0] (by decide +kernel))
private def curve96433a0 : Chart := ⟨96433,29849084,2407041,3581049374537534923819463891728441697102259392,3016740808813422263291196272027698452655241305,7689395164259126875008663178034535335985821342766,-649392210948495566213609536744256371406856425,-547059752267977894832845406793084582011677772,53164301146207680121,-74132569915158334316289798064655925313890013358500486519140729419654,590454084797576571266,-823332156714891978612785658410417392708736193465054697963798212602165,242247,24,17⟩
private def box96433a0 := curve96433a0.asBox
private theorem pass96433a0 : window curve96433a0 box96433a0 qs29 0 18=true := by decide +kernel
private theorem no96433a0 {u v:ℤ} : ¬ Parameters curve96433a0 u v := by
  apply misses (b:=box96433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass96433a0
private def curve96433a1 : Chart := ⟨96433,29849084,2407041,140390401497072302723551545677788015578407492563686437128327380194586,118267415236800741336329853052686187819763706039418868647044923523125,301452775841559541302888157540257487177065818610867078924031968224270708,58025705519078917156555544454003464128397204534564863819523438710567,48881904573628120975736742727062123146702754013246523254592781257266,-24237125927958633549145708064612,-3019836431517575910918910253413056296578152198826557706021947918831275496878821339069411887961958070311,146982562445074520678390734569763,18313363481658792268978017233327896950761894822868919544285774514196853284459103027652470258524042058141,242247,33,12⟩
private def box96433a1 := curve96433a1.asBox
private theorem pass96433a1 : window curve96433a1 box96433a1 qs29 0 13=true := by decide +kernel
private theorem no96433a1 {u v:ℤ} : ¬ Parameters curve96433a1 u v := by
  apply misses (b:=box96433a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass96433a1
private def shape96433o0 : Shape 96433:=doubleShape curve96433a0 curve96433a1 73 1321 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no96433a0 no96433a1
private def shape96433o1 : Shape 96433:=badShape 96433 73 18414604 23614911 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic96433 : PowerfulEuclid.Cube.Primitive.SquareGoal 96433:=squareGoal (by decide +kernel) (clearNorm 96433 73 (by norm_num) (by decide) (by decide) [shape96433o0,shape96433o1] (by decide +kernel))
private def curve96497a0 : Chart := ⟨96497,26622092,13777247,322163257,26622092,1583632256822,-96390485,-7965267,-14,6633466392333,369,-174839221340777,242126,18,7⟩
private def box96497a0 := curve96497a0.asBox
private theorem pass96497a0 : window curve96497a0 box96497a0 qs29 0 8=true := by decide +kernel
private theorem no96497a0 {u v:ℤ} : ¬ Parameters curve96497a0 u v := by
  apply misses (b:=box96497a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass96497a0
private def shape96497o0 : Shape 96497:=primeShape curve96497a0 (by
  constructor
  · change Nat.Prime 96497;norm_num
  · decide +kernel) no96497a0
theorem viaConic96497 : PowerfulEuclid.Cube.Primitive.SquareGoal 96497:=squareGoal (by decide +kernel) (clearNorm 96497 96497 (by norm_num) (by decide) (by decide) [shape96497o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,139,5,3,0,223,3,5,13,3,29,23,3,157,7,3,0,5,3,0,0,3,5,0,3,0,43,3,7,0,3]
private def accepted : List ℕ:=[96017,96097,96289,96337,96353,96401,96433,96497]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6001+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6001 {b : ℕ} (lo : 96017≤b) (hi : b<96529) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6001,by omega⟩
  have eq : 16*(6001+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic96017
  · exact viaConic96097
  · exact viaConic96289
  · exact viaConic96337
  · exact viaConic96353
  · exact viaConic96401
  · exact viaConic96433
  · exact viaConic96497
#print axioms conicRange6001
end PrimeQuartic191889.AllSmall
