import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve83233a0 : Chart := ⟨83233,23638176,4225231,125450589971551,47916856246750,516665109653907674,-20943885143887,-7999684448799,35372,-3051077860105373790347,158959,-13711305144308778478451,270524,18,11⟩
private def box83233a0 := curve83233a0.asBox
private theorem pass83233a0 : window curve83233a0 box83233a0 qs29 0 12=true := by decide +kernel
private theorem no83233a0 {u v:ℤ} : ¬ Parameters curve83233a0 u v := by
  apply misses (b:=box83233a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83233a0
private def shape83233o0 : Shape 83233:=primeShape curve83233a0 (by
  constructor
  · change Nat.Prime 83233;norm_num
  · decide +kernel) no83233a0
theorem viaConic83233 : PowerfulEuclid.Cube.Primitive.SquareGoal 83233:=squareGoal (by decide +kernel) (clearNorm 83233 83233 (by norm_num) (by decide) (by decide) [shape83233o0] (by decide +kernel))
private def curve83393a0 : Chart := ⟨83393,22758239,7874656,3927654175669430964918943851558881262114439624,835574140584367738217290655988366875006075425,16837546375023962438390174377264136995826746027217,-1149411983414731586001185329144017174706798465,-244527366021333509777994675787995562962513876,-743996756657257368695,3665998864029402034780960939421036887412349706562213225190274528629397,-23678188921403840597,116672838841592971667278577543382058649948046913437893892954405423318,270135,14,12⟩
private def box83393a0 := curve83393a0.asBox
private theorem pass83393a0 : window curve83393a0 box83393a0 qs29 0 13=true := by decide +kernel
private theorem no83393a0 {u v:ℤ} : ¬ Parameters curve83393a0 u v := by
  apply misses (b:=box83393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83393a0
private def curve83393a1 : Chart := ⟨83393,22758239,7874656,204661481542677102093079095121503237109105680814025500399562068783044,43539943666653876843086885274356698189614148964286957004746072511325,877367770310022813558631832890055320354946029168926643212512214819848027,-31007007286888500244189769150364405884593254994464897030879380414309,-6596470133834799469767141471679541206219953184788823070334636556396,53214329021454100982439351272769,-7073494251714942656101095429446914216696946483465711392413676247656660755894761288060226846384132082426,-213671561940056218452258293386231,28402210324377050651937674756241035590457444080979427391810751937783818854351614738250739240805248192245,270135,17,10⟩
private def box83393a1 := curve83393a1.asBox
private theorem pass83393a1 : window curve83393a1 box83393a1 qs29 0 11=true := by decide +kernel
private theorem no83393a1 {u v:ℤ} : ¬ Parameters curve83393a1 u v := by
  apply misses (b:=box83393a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83393a1
private def shape83393o0 : Shape 83393:=doubleShape curve83393a0 curve83393a1 89 937 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no83393a0 no83393a1
private def curve83393a2 : Chart := ⟨83393,20616671,12445904,1507954315337028350551642875359790818984034300,834348894761166860022459969654413106211877023,1100391479528733094886182541045202592173377108471,222072479990016340180318790975339931011513213,122872375079300729917297620209560895008909143,116192338542530483943,18829174039528176176036857561493732768809533716949636010081888495340,165481491221853658595,26816568438343420084786857775793621281764799306567973249512670164293,270135,49,23⟩
private def box83393a2 := curve83393a2.asBox
private theorem pass83393a2 : window curve83393a2 box83393a2 qs29 0 24=true := by decide +kernel
private theorem no83393a2 {u v:ℤ} : ¬ Parameters curve83393a2 u v := by
  apply misses (b:=box83393a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83393a2
private def curve83393a3 : Chart := ⟨83393,20616671,12445904,211756522773047406739187517831316652816748215062471683730970685211176,117164571192378648895603114992400589015192888533901716734324105611875,154523960722256977163603847755603359046823318273897311805285875550787789,104228031290433688017252359293398842632625843226766741957114723098893,57669215722141722909989289105026404961632768158599486315282707370701,-57975795172334391364082726831130,-4409509505382389130599498288381279470465921127208100782299996843173294954002567639144934300433647304393,-78020026519849260637939269150437,-5934028977555618234758366684531566498041473386398436646992043596548986090251991269943173195883808486398,270135,39,31⟩
private def box83393a3 := curve83393a3.asBox
private theorem pass83393a3 : window curve83393a3 box83393a3 qs29 0 32=true := by decide +kernel
private theorem no83393a3 {u v:ℤ} : ¬ Parameters curve83393a3 u v := by
  apply misses (b:=box83393a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤31 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83393a3
private def shape83393o1 : Shape 83393:=doubleShape curve83393a2 curve83393a3 89 937 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no83393a2 no83393a3
theorem viaConic83393 : PowerfulEuclid.Cube.Primitive.SquareGoal 83393:=squareGoal (by decide +kernel) (clearNorm 83393 89 (by norm_num) (by decide) (by decide) [shape83393o0,shape83393o1] (by decide +kernel))
private def curve83537a0 : Chart := ⟨83537,24123697,1002188,7584529182601,664164347459,36972686834489384,33949407875,2972892026,1429,236492198337996051,-112519,-18621319569484239092,269785,32,3⟩
private def box83537a0 := curve83537a0.asBox
private theorem pass83537a0 : window curve83537a0 box83537a0 qs29 0 4=true := by decide +kernel
private theorem no83537a0 {u v:ℤ} : ¬ Parameters curve83537a0 u v := by
  apply misses (b:=box83537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83537a0
private def shape83537o0 : Shape 83537:=primeShape curve83537a0 (by
  constructor
  · change Nat.Prime 83537;norm_num
  · decide +kernel) no83537a0
theorem viaConic83537 : PowerfulEuclid.Cube.Primitive.SquareGoal 83537:=squareGoal (by decide +kernel) (clearNorm 83537 83537 (by norm_num) (by decide) (by decide) [shape83537o0] (by decide +kernel))
private def curve83569a0 : Chart := ⟨83569,23347872,6205175,500017820146950456699438281324011022,33979209802549157230984851732330559,2366341579238750211413161572510438951146,-62752571854512182158021777090834393,-4264413624433131516879357177444213,-3584808839447079,1064607407962851551062460290007944024862699931707488349,-10045401583149421,2983257802676065808645884212256638714785580363215507670,269708,13,10⟩
private def box83569a0 := curve83569a0.asBox
private theorem pass83569a0 : window curve83569a0 box83569a0 qs29 0 11=true := by decide +kernel
private theorem no83569a0 {u v:ℤ} : ¬ Parameters curve83569a0 u v := by
  apply misses (b:=box83569a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83569a0
private def curve83569a1 : Chart := ⟨83569,23347872,6205175,10355794198338295872174041779842581499074920825894516193493608,703738326033947427599780885806997392394728926955119694080199,49008946101891815144843171595324314850456343668659751606934274356,-533261637798167364181260120991374628611164434932803144917287,-36238326596179447489215536650400127889674070142609594533714,23304008025274045206449449731,-58811589298893959248425769933798700937597961698101912204201934177241445788677239827411805167,42631513016351944964872610503,-107587803436600415392652716896795554986228350544037198175986418765200633614322649291775599000,269708,17,8⟩
private def box83569a1 := curve83569a1.asBox
private theorem pass83569a1 : window curve83569a1 box83569a1 qs29 0 9=true := by decide +kernel
private theorem no83569a1 {u v:ℤ} : ¬ Parameters curve83569a1 u v := by
  apply misses (b:=box83569a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83569a1
private def shape83569o0 : Shape 83569:=doubleShape curve83569a0 curve83569a1 193 433 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no83569a0 no83569a1
private def shape83569o1 : Shape 83569:=badShape 83569 193 6829847 23172840 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic83569 : PowerfulEuclid.Cube.Primitive.SquareGoal 83569:=squareGoal (by decide +kernel) (clearNorm 83569 193 (by norm_num) (by decide) (by decide) [shape83569o0,shape83569o1] (by decide +kernel))
private def curve83617a0 : Chart := ⟨83617,17308772,16883127,1147740035660028,5552662729783,4752393433273722938,-120267527466103,-581843445916,-448823,223507624586631162251070,183521,-91390910830690801334777,269592,14,13⟩
private def box83617a0 := curve83617a0.asBox
private theorem pass83617a0 : window curve83617a0 box83617a0 qs29 0 14=true := by decide +kernel
private theorem no83617a0 {u v:ℤ} : ¬ Parameters curve83617a0 u v := by
  apply misses (b:=box83617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83617a0
private def shape83617o0 : Shape 83617:=primeShape curve83617a0 (by
  constructor
  · change Nat.Prime 83617;norm_num
  · decide +kernel) no83617a0
theorem viaConic83617 : PowerfulEuclid.Cube.Primitive.SquareGoal 83617:=squareGoal (by decide +kernel) (clearNorm 83617 83617 (by norm_num) (by decide) (by decide) [shape83617o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,59,3,11,31,3,23,5,3,7,0,3,5,181,3,13,7,3,17,0,3,0,5,3,0,11,3,5,13,3,7]
private def accepted : List ℕ:=[83233,83393,83537,83569,83617]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5201+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5201 {b : ℕ} (lo : 83217≤b) (hi : b<83729) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5201,by omega⟩
  have eq : 16*(5201+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact viaConic83233
  · exact viaConic83393
  · exact viaConic83537
  · exact viaConic83569
  · exact viaConic83617
#print axioms conicRange5201
end PrimeQuartic191889.AllSmall
