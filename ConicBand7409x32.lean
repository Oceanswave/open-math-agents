import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape118609o0 : Shape 118609:=badShape 118609 17 24438952 32731335 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve118609a0 : Chart := ⟨118609,27612377,30102480,3650840952448994335255924595975179303131767,1344251133709154287056452711430465089146516,4761812098226697590966613228665471524420447611,-154240600823959690359268992336204740103507,-56791874864476347782990836884021980779933,8965066427104243977,-1803564011397243491542030783032399059723305592079890358147048032,9144844852972712317,-1839731272572434615217430699250261390233572075014718545574127385,207414,22,21⟩
private def box118609a0 := curve118609a0.asBox
private theorem pass118609a0 : window curve118609a0 box118609a0 qs29 0 22=true := by decide +kernel
private theorem no118609a0 {u v:ℤ} : ¬ Parameters curve118609a0 u v := by
  apply misses (b:=box118609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118609a0
private def curve118609a1 : Chart := ⟨118609,27612377,30102480,4009616860383085028630193616546547943114973426820887039250667,1476353552559599034291639151276733179577835783519079294235512,5229765507161448693616565630992373460696310935460241407254305495,288607397174497910405938669910440548118609945503292948383299,106266152340760110077145198982547571665427004358329204758267,5026329672234144746769610688,1892072480534232966246336321394397825687573859808066434647594636723772944557610289390952557,-11061540548297566063095315173,-4163920361086178896946092392334017926063345637411663655343952282678212113575711947561385970,207414,24,17⟩
private def box118609a1 := curve118609a1.asBox
private theorem pass118609a1 : window curve118609a1 box118609a1 qs29 0 18=true := by decide +kernel
private theorem no118609a1 {u v:ℤ} : ¬ Parameters curve118609a1 u v := by
  apply misses (b:=box118609a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118609a1
private def shape118609o1 : Shape 118609:=doubleShape curve118609a0 curve118609a1 17 6977 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no118609a0 no118609a1
theorem viaConic118609 : PowerfulEuclid.Cube.Primitive.SquareGoal 118609:=squareGoal (by decide +kernel) (clearNorm 118609 17 (by norm_num) (by decide) (by decide) [shape118609o0,shape118609o1] (by decide +kernel))
private def curve118673a0 : Chart := ⟨118673,39299911,11261536,5973557168432201743529872,966192761980145487383001,35152125730718384167590183373,568793543263969846775943,91999488590635693299727,16406119658,54913496977281600267446228645865440167,17574735133,58825010710678326509054980511397314014,207331,11,8⟩
private def box118673a0 := curve118673a0.asBox
private theorem pass118673a0 : window curve118673a0 box118673a0 qs29 0 9=true := by decide +kernel
private theorem no118673a0 {u v:ℤ} : ¬ Parameters curve118673a0 u v := by
  apply misses (b:=box118673a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118673a0
private def shape118673o0 : Shape 118673:=primeShape curve118673a0 (by
  constructor
  · change Nat.Prime 118673;norm_num
  · decide +kernel) no118673a0
theorem viaConic118673 : PowerfulEuclid.Cube.Primitive.SquareGoal 118673:=squareGoal (by decide +kernel) (clearNorm 118673 118673 (by norm_num) (by decide) (by decide) [shape118673o0] (by decide +kernel))
private def curve118801a0 : Chart := ⟨118801,11984840,39154599,11593806093906747587161578,69497016472885056239639,39342140053542236218810034302,-5070449288796495836226701,-30393909894147371825121,9029763017,-155365556035663817276075064034999801493,-57623598539,991468149378077988719911719869397100278,207163,29,5⟩
private def box118801a0 := curve118801a0.asBox
private theorem pass118801a0 : window curve118801a0 box118801a0 qs29 0 6=true := by decide +kernel
private theorem no118801a0 {u v:ℤ} : ¬ Parameters curve118801a0 u v := by
  apply misses (b:=box118801a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118801a0
private def shape118801o0 : Shape 118801:=primeShape curve118801a0 (by
  constructor
  · change Nat.Prime 118801;norm_num
  · decide +kernel) no118801a0
theorem viaConic118801 : PowerfulEuclid.Cube.Primitive.SquareGoal 118801:=squareGoal (by decide +kernel) (clearNorm 118801 118801 (by norm_num) (by decide) (by decide) [shape118801o0] (by decide +kernel))
private def curve118897a0 : Chart := ⟨118897,33090057,24204032,29731369120911,753359810096,167770838112328749,12079470541738,306080342159,22652,1544031006116033870297,56249,3834107366370333267276,207038,26,3⟩
private def box118897a0 := curve118897a0.asBox
private theorem pass118897a0 : window curve118897a0 box118897a0 qs29 0 4=true := by decide +kernel
private theorem no118897a0 {u v:ℤ} : ¬ Parameters curve118897a0 u v := by
  apply misses (b:=box118897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118897a0
private def shape118897o0 : Shape 118897:=primeShape curve118897a0 (by
  constructor
  · change Nat.Prime 118897;norm_num
  · decide +kernel) no118897a0
theorem viaConic118897 : PowerfulEuclid.Cube.Primitive.SquareGoal 118897:=squareGoal (by decide +kernel) (clearNorm 118897 118897 (by norm_num) (by decide) (by decide) [shape118897o0] (by decide +kernel))
private def curve118913a0 : Chart := ⟨118913,36539111,18610724,2193841453264,13373682875,13219756345900391,-931251081747,-5676917366,-4584,25723473474536954707,33653,-188846433865312420758,207017,25,3⟩
private def box118913a0 := curve118913a0.asBox
private theorem pass118913a0 : window curve118913a0 box118913a0 qs29 0 4=true := by decide +kernel
private theorem no118913a0 {u v:ℤ} : ¬ Parameters curve118913a0 u v := by
  apply misses (b:=box118913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118913a0
private def shape118913o0 : Shape 118913:=primeShape curve118913a0 (by
  constructor
  · change Nat.Prime 118913;norm_num
  · decide +kernel) no118913a0
theorem viaConic118913 : PowerfulEuclid.Cube.Primitive.SquareGoal 118913:=squareGoal (by decide +kernel) (clearNorm 118913 118913 (by norm_num) (by decide) (by decide) [shape118913o0] (by decide +kernel))
private def curve118961a0 : Chart := ⟨118961,40062584,8859575,1831394054343877390122819968714339110971,1465314744901356135423458628094302649250,894007059314917422571322156469785612302762,371381173039231158796686275640750037117,297145394538321365297939460601709771681,-14396857975863300,-2610037530523577023548459344631598127236431836967781787759,760575194222157661,137886322490171893701471387580086064119969640511342427492949,206954,289,5⟩
private def box118961a0 := curve118961a0.asBox
private theorem pass118961a0 : window curve118961a0 box118961a0 qs29 0 6=true := by decide +kernel
private theorem no118961a0 {u v:ℤ} : ¬ Parameters curve118961a0 u v := by
  apply misses (b:=box118961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118961a0
private def curve118961a1 : Chart := ⟨118961,40062584,8859575,243660158056287457737262401775271948166410565033428923511910735436,194954669366766694349911592464680588704380920759855914530873980875,118944309587240408301795705519469418038327017957349293504306554584492,-12930011811325773380271721521142091706909392208269382671923379479,-10345417969412492188146453609279803956484408919101491077949890709,-887533545766135845314732837923,5601996674851515254786017926478074548499804173966176048097855983175337236492675651209500862036591,372275222848925591392467555909,-2349752942272236078671584783950739288333971835220472766082491755252334076845863882566086300559140,206954,73,20⟩
private def box118961a1 := curve118961a1.asBox
private theorem pass118961a1 : window curve118961a1 box118961a1 qs29 0 21=true := by decide +kernel
private theorem no118961a1 {u v:ℤ} : ¬ Parameters curve118961a1 u v := by
  apply misses (b:=box118961a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118961a1
private def shape118961o0 : Shape 118961:=doubleShape curve118961a0 curve118961a1 337 353 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no118961a0 no118961a1
private def curve118961a2 : Chart := ⟨118961,39376600,11531959,491300767491766577859392437008505196502833,39076946245758916344738431539204970848500,3000276972412617447928038460960567733304268720,144267463308582509800161718228582243694565,11474706089922710364389313647540085766997,-6834291750478430906,-6021099668789049711981551258643083495577845194430981431610535585,7853937157191454445,6919420496285516696883315740138523715730501568864170969328699454,206954,9,9⟩
private def box118961a2 := curve118961a2.asBox
private theorem pass118961a2 : window curve118961a2 box118961a2 qs29 0 10=true := by decide +kernel
private theorem no118961a2 {u v:ℤ} : ¬ Parameters curve118961a2 u v := by
  apply misses (b:=box118961a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118961a2
private def curve118961a3 : Chart := ⟨118961,39376600,11531959,74357315497160968739950967088620913083729014625761106450169268564001,5914211849282710119770385164058904312922124950048107869904712764500,454085473050458015090127319439694424168583324695926734554539110998312840,-35025385226281868915754728661005124465316747316274872521437066686076,-2785839522930018791477562597334807222977047702803425024773261665999,-61929650160427396990510278236039,13246326437078110682790082116988879735186420448544697493666136712688014349539094608020560896113753258200,72347078107022382407722282100086,-15474542660775008100646505353718224055193051105230772879601214636368231923887169993010709423641232325159,206954,13,6⟩
private def box118961a3 := curve118961a3.asBox
private theorem pass118961a3 : window curve118961a3 box118961a3 qs29 0 7=true := by decide +kernel
private theorem no118961a3 {u v:ℤ} : ¬ Parameters curve118961a3 u v := by
  apply misses (b:=box118961a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass118961a3
private def shape118961o1 : Shape 118961:=doubleShape curve118961a2 curve118961a3 337 353 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no118961a2 no118961a3
theorem viaConic118961 : PowerfulEuclid.Cube.Primitive.SquareGoal 118961:=squareGoal (by decide +kernel) (clearNorm 118961 337 (by norm_num) (by decide) (by decide) [shape118961o0,shape118961o1] (by decide +kernel))
private def ws : Array ℕ:=#[3,53,283,3,0,5,3,7,0,3,5,227,3,149,7,3,0,131,3,157,5,3,0,0,3,5,0,3,7,11,3,13]
private def accepted : List ℕ:=[118609,118673,118801,118897,118913,118961]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7409+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7409 {b : ℕ} (lo : 118545≤b) (hi : b<119057) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7409,by omega⟩
  have eq : 16*(7409+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic118609
  · exact viaConic118673
  · exact viaConic118801
  · exact viaConic118897
  · exact viaConic118913
  · exact viaConic118961
#print axioms conicRange7409
end PrimeQuartic191889.AllSmall
