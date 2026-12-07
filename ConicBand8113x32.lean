import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve129841a0 : Chart := ⟨129841,36010936,29869065,15409824464090424624844,4473740305154613124125,60927811422629273879562364,-1735904013600494900633,-503963154779686078871,-921360299,6323726647255251535849237754347107,-630698219,4328776851135766575999525354167968,193807,11,11⟩
private def box129841a0 := curve129841a0.asBox
private theorem pass129841a0 : window curve129841a0 box129841a0 qs29 0 12=true := by decide +kernel
private theorem no129841a0 {u v:ℤ} : ¬ Parameters curve129841a0 u v := by
  apply misses (b:=box129841a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass129841a0
private def shape129841o0 : Shape 129841:=primeShape curve129841a0 (by
  constructor
  · change Nat.Prime 129841;norm_num
  · decide +kernel) no129841a0
theorem viaConic129841 : PowerfulEuclid.Cube.Primitive.SquareGoal 129841:=squareGoal (by decide +kernel) (clearNorm 129841 129841 (by norm_num) (by decide) (by decide) [shape129841o0] (by decide +kernel))
private def curve129889a0 : Chart := ⟨129889,46504512,5357935,2885780907991493792645883776329078249485359,2414009985495225885961531041946261986987264,6451715324752278482213461578083495181558462840,-731262182105516895092019752671594252295645,-611714563891261782948801767442873877496881,2225546120080099507,-3638493079208884503999125673779188845538066833556263485223874921,-17180181128336556510,28087474607247344929890549382493744435897298667552164308679653173,193753,26,12⟩
private def box129889a0 := curve129889a0.asBox
private theorem pass129889a0 : window curve129889a0 box129889a0 qs29 0 13=true := by decide +kernel
private theorem no129889a0 {u v:ℤ} : ¬ Parameters curve129889a0 u v := by
  apply misses (b:=box129889a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass129889a0
private def curve129889a1 : Chart := ⟨129889,46504512,5357935,971417852558300108894304880970140910591514377334667591989681402143,812609297424521507472084244456458589620731955280259283355791426816,2171790460160189008590814752575168041656403748488264838801656073518584,136495045947786334059630290696189283366801387690369144405967891433,114180672197293891787830635357181242983101488666917356709426126303,4721195231176595823065898153783,1440723663290842181263094809119090763204665095580721334407420809413912033792792733373177608706834190,-2788907997004723560699719640014,-851065365713421363303839222976008219537232488139765699671167224160898144424127673119092275539967573,193753,21,15⟩
private def box129889a1 := curve129889a1.asBox
private theorem pass129889a1 : window curve129889a1 box129889a1 qs29 0 16=true := by decide +kernel
private theorem no129889a1 {u v:ℤ} : ¬ Parameters curve129889a1 u v := by
  apply misses (b:=box129889a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass129889a1
private def shape129889o0 : Shape 129889:=doubleShape curve129889a0 curve129889a1 193 673 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no129889a0 no129889a1
private def shape129889o1 : Shape 129889:=badShape 129889 193 6604687 46343880 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic129889 : PowerfulEuclid.Cube.Primitive.SquareGoal 129889:=squareGoal (by decide +kernel) (clearNorm 129889 193 (by norm_num) (by decide) (by decide) [shape129889o0,shape129889o1] (by decide +kernel))
private def curve129937a0 : Chart := ⟨129937,7175313,46285228,16060564144827788851,360812117575506816,36241508097712876500267,5026965370586970688,112934390347947259,-10083976,-114388709921272435817950058475,37055939,420348189754851279302070182624,193699,20,9⟩
private def box129937a0 := curve129937a0.asBox
private theorem pass129937a0 : window curve129937a0 box129937a0 qs29 0 10=true := by decide +kernel
private theorem no129937a0 {u v:ℤ} : ¬ Parameters curve129937a0 u v := by
  apply misses (b:=box129937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass129937a0
private def shape129937o0 : Shape 129937:=primeShape curve129937a0 (by
  constructor
  · change Nat.Prime 129937;norm_num
  · decide +kernel) no129937a0
theorem viaConic129937 : PowerfulEuclid.Cube.Primitive.SquareGoal 129937:=squareGoal (by decide +kernel) (clearNorm 129937 129937 (by norm_num) (by decide) (by decide) [shape129937o0] (by decide +kernel))
private def curve129953a0 : Chart := ⟨129953,21708529,41513344,12371691490609,1565515579392,40760385498801673,5432187461369,687389764561,-22928,-410345923151754975541,16563,296430544537792989353,193681,15,10⟩
private def box129953a0 := curve129953a0.asBox
private theorem pass129953a0 : window curve129953a0 box129953a0 qs29 0 11=true := by decide +kernel
private theorem no129953a0 {u v:ℤ} : ¬ Parameters curve129953a0 u v := by
  apply misses (b:=box129953a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass129953a0
private def shape129953o0 : Shape 129953:=primeShape curve129953a0 (by
  constructor
  · change Nat.Prime 129953;norm_num
  · decide +kernel) no129953a0
theorem viaConic129953 : PowerfulEuclid.Cube.Primitive.SquareGoal 129953:=squareGoal (by decide +kernel) (clearNorm 129953 129953 (by norm_num) (by decide) (by decide) [shape129953o0] (by decide +kernel))
private def curve130033a0 : Chart := ⟨130033,45247816,12300759,490829095665764666312142936874169065304409161,297511406584863874322601476754778058039290062,1817493452566987208533001310269469009023939194466,-149926619849396823029938564067782408337836624,-90876600327463862606156865464269974894852967,113866574804850683752,-63214624498027835052618760761917455268825233601820184775977477853317,133818272239560865013,-74291088891507956758681524695078251470927128779470621886742311464685,193592,20,8⟩
private def box130033a0 := curve130033a0.asBox
private theorem pass130033a0 : window curve130033a0 box130033a0 qs29 0 9=true := by decide +kernel
private theorem no130033a0 {u v:ℤ} : ¬ Parameters curve130033a0 u v := by
  apply misses (b:=box130033a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130033a0
private def curve130033a1 : Chart := ⟨130033,45247816,12300759,3203926911074837051047113626798139749851926795584865202064367505,1942029945228978049285174272774207628450331471840197696565811822,11863836590507226115751114274814089210533836295861070888422974040326,1174326916020379131771262730141170786412708059655693523992864077,711807135336584475438875111163379117864293946486984516194757159,118005886130310685489263021825,513139257642488596972172109078288744291706265742754348784613042331943202359832611498626814653039,650171914064481685010933567284,2827221118060389808610470200661555255793582376432135416533213264770880102150304108638514119793291,193592,18,9⟩
private def box130033a1 := curve130033a1.asBox
private theorem pass130033a1 : window curve130033a1 box130033a1 qs29 0 10=true := by decide +kernel
private theorem no130033a1 {u v:ℤ} : ¬ Parameters curve130033a1 u v := by
  apply misses (b:=box130033a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130033a1
private def shape130033o0 : Shape 130033:=doubleShape curve130033a0 curve130033a1 17 7649 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no130033a0 no130033a1
private def curve130033a2 : Chart := ⟨130033,16797024,43778231,1140401787723547449117497542431695048657,105356801238938383158606839674812627024,3337443003737599045394108093306880023390544,-13895372300219333911042508492913412683,-1283733499311340794352996858889440063,169182761216052263,-6879902194721325370471159920155122862458502769947930559906,-171810936577977640,6986778269509654998420695944467597606299226757523041331353,193592,12,12⟩
private def box130033a2 := curve130033a2.asBox
private theorem pass130033a2 : window curve130033a2 box130033a2 qs29 0 13=true := by decide +kernel
private theorem no130033a2 {u v:ℤ} : ¬ Parameters curve130033a2 u v := by
  apply misses (b:=box130033a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130033a2
private def curve130033a3 : Chart := ⟨130033,16797024,43778231,1863419175890943547677500302567724311143789537120364115497,172153258465929400629032082434327480714767789900032160080,5453389637669527534588017954552111062019563370175035517824864,399958790223901052019743158783450632917773960759389531441,36950467119785270384007368234369507142951354288160452073,-206463137671014490030750259,-241664989266701763333715249624039060542631396444445192851238119912978027454173844047861,-337409121074522797732018350,-394937190932797121462238498598487612603116630141906114739540784830575139094905826513511,193592,15,10⟩
private def box130033a3 := curve130033a3.asBox
private theorem pass130033a3 : window curve130033a3 box130033a3 qs29 0 11=true := by decide +kernel
private theorem no130033a3 {u v:ℤ} : ¬ Parameters curve130033a3 u v := by
  apply misses (b:=box130033a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130033a3
private def shape130033o1 : Shape 130033:=doubleShape curve130033a2 curve130033a3 17 7649 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no130033a2 no130033a3
theorem viaConic130033 : PowerfulEuclid.Cube.Primitive.SquareGoal 130033:=squareGoal (by decide +kernel) (clearNorm 130033 17 (by norm_num) (by decide) (by decide) [shape130033o0,shape130033o1] (by decide +kernel))
private def curve130241a0 : Chart := ⟨130241,40191239,24370180,3060,121,18912949,-961,-38,0,1,1,-5939656,193360,14,5⟩
private def box130241a0 := curve130241a0.asBox
private theorem pass130241a0 : window curve130241a0 box130241a0 qs29 0 6=true := by decide +kernel
private theorem no130241a0 {u v:ℤ} : ¬ Parameters curve130241a0 u v := by
  apply misses (b:=box130241a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130241a0
private def shape130241o0 : Shape 130241:=primeShape curve130241a0 (by
  constructor
  · change Nat.Prime 130241;norm_num
  · decide +kernel) no130241a0
theorem viaConic130241 : PowerfulEuclid.Cube.Primitive.SquareGoal 130241:=squareGoal (by decide +kernel) (clearNorm 130241 130241 (by norm_num) (by decide) (by decide) [shape130241o0] (by decide +kernel))
private def shape130289o0 : Shape 130289:=badShape 130289 113 5994560 46644937 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve130289a0 : Chart := ⟨130289,45304688,12616265,313229591022202437892808059729543173386701713003,115983940949579201447098286162707862033556964624,1708458326366053220636339749764649119140135450574188,21340280052904713243496086888053520653270911067,7901966648253677457014782985829772970691051603,-4302031599342644623566,-500743495666179879302681122183906616842569927325584988305440356966722605,4164025359007679612123,484679985760851251390530222205866205425751709242538163800676049703239529,193306,10,10⟩
private def box130289a0 := curve130289a0.asBox
private theorem pass130289a0 : window curve130289a0 box130289a0 qs29 0 11=true := by decide +kernel
private theorem no130289a0 {u v:ℤ} : ¬ Parameters curve130289a0 u v := by
  apply misses (b:=box130289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130289a0
private def curve130289a1 : Chart := ⟨130289,45304688,12616265,434975005726472242691542379810615584854868054913543331099895507866320587,161064333717902087613094616562002847077371022713237507876964850743352464,2372498293885133290077938123162494814440878356654041567303582935543206792972,111291122794218196421575913500211153937416269597510444563276461930837903,41209334572294658042058305636445738465553675821925082784584847988172339,6963747490085437265046734282057910,4227125532031708096321910958065997074998545963770365723115731185419359080680321275049958797285097795639883433,-3229223371783992163225273339498877,-1960199243717000445897141489951223327115479448189704341886702024338375125824426883282097178223949083656573414,193306,10,10⟩
private def box130289a1 := curve130289a1.asBox
private theorem pass130289a1 : window curve130289a1 box130289a1 qs29 0 11=true := by decide +kernel
private theorem no130289a1 {u v:ℤ} : ¬ Parameters curve130289a1 u v := by
  apply misses (b:=box130289a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130289a1
private def shape130289o1 : Shape 130289:=doubleShape curve130289a0 curve130289a1 113 1153 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no130289a0 no130289a1
theorem viaConic130289 : PowerfulEuclid.Cube.Primitive.SquareGoal 130289:=squareGoal (by decide +kernel) (clearNorm 130289 113 (by norm_num) (by decide) (by decide) [shape130289o0,shape130289o1] (by decide +kernel))
private def ws : Array ℕ:=#[271,3,0,7,3,0,5,3,0,0,3,5,71,3,0,47,3,7,11,3,37,5,3,349,7,3,5,0,3,11,0,3]
private def accepted : List ℕ:=[129841,129889,129937,129953,130033,130241,130289]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8113+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8113 {b : ℕ} (lo : 129809≤b) (hi : b<130321) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8113,by omega⟩
  have eq : 16*(8113+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic129841
  · exact viaConic129889
  · exact viaConic129937
  · exact viaConic129953
  · exact viaConic130033
  · exact viaConic130241
  · exact viaConic130289
#print axioms conicRange8113
end PrimeQuartic191889.AllSmall
