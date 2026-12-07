import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve74561a0 : Chart := ⟨74561,17820385,9846016,16225172728408967,9281081090160,68471603395584820585,-3762191147654486,-2152038791977,653045,-10368242227524249757663779,1559934,-24766706078372567007589813,293795,14,13⟩
private def box74561a0 := curve74561a0.asBox
private theorem pass74561a0 : window curve74561a0 box74561a0 qs29 0 14=true := by decide +kernel
private theorem no74561a0 {u v:ℤ} : ¬ Parameters curve74561a0 u v := by
  apply misses (b:=box74561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass74561a0
private def shape74561o0 : Shape 74561:=primeShape curve74561a0 (by
  constructor
  · change Nat.Prime 74561;norm_num
  · decide +kernel) no74561a0
theorem viaConic74561 : PowerfulEuclid.Cube.Primitive.SquareGoal 74561:=squareGoal (by decide +kernel) (clearNorm 74561 74561 (by norm_num) (by decide) (by decide) [shape74561o0] (by decide +kernel))
private def curve74593a0 : Chart := ⟨74593,20294001,1788184,169001317771921603364760954635107431178754741,27991791186268233794123143931734751279552640,739463514120773069340414056448060863559440430381,-75843924969646610994709023671744390614992763,-12562075482526599357040397471249514064370659,-23027793565625744639,7641872487924583763932190134361929958463489639120981954351598833641,-204899206745353880826,67996684370239731044235324001334853976961711708706604706200834370935,293700,14,12⟩
private def box74593a0 := curve74593a0.asBox
private theorem pass74593a0 : window curve74593a0 box74593a0 qs29 0 13=true := by decide +kernel
private theorem no74593a0 {u v:ℤ} : ¬ Parameters curve74593a0 u v := by
  apply misses (b:=box74593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass74593a0
private def curve74593a1 : Chart := ⟨74593,20294001,1788184,339667896614456632964408080391250595874798994327681662263884382853,56259400577824818851300742130902573794720498358707836997649484800,1486213360794681596433846756984371798346707536955142810659037975190653,-108234075245368592495750019888171908733278018692110518259811266933,-17926875798660515658602263404773495752480984652104770728918607283,4330789243013296444516109992834,-2050962499251483756043808197782613151278743455592011042523437446018142904894702594924146933607880645,8332946036273192848023893369809,-3946292204418440955997347869780253165976211020659047569486464260316522548238023221276738790192009706,293700,17,9⟩
private def box74593a1 := curve74593a1.asBox
private theorem pass74593a1 : window curve74593a1 box74593a1 qs29 0 10=true := by decide +kernel
private theorem no74593a1 {u v:ℤ} : ¬ Parameters curve74593a1 u v := by
  apply misses (b:=box74593a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass74593a1
private def shape74593o0 : Shape 74593:=doubleShape curve74593a0 curve74593a1 97 769 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no74593a0 no74593a1
private def shape74593o1 : Shape 74593:=badShape 74593 97 10550384 17427951 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic74593 : PowerfulEuclid.Cube.Primitive.SquareGoal 74593:=squareGoal (by decide +kernel) (clearNorm 74593 97 (by norm_num) (by decide) (by decide) [shape74593o0,shape74593o1] (by decide +kernel))
private def curve74609a0 : Chart := ⟨74609,19613648,5533175,1855387010219329831,109779287258465606,8064044623334292293150,174046860166600995,10297981042997941,-18817071,-14234316794793697575295789771,12960631,9804168114922021360232070500,293653,14,12⟩
private def box74609a0 := curve74609a0.asBox
private theorem pass74609a0 : window curve74609a0 box74609a0 qs29 0 13=true := by decide +kernel
private theorem no74609a0 {u v:ℤ} : ¬ Parameters curve74609a0 u v := by
  apply misses (b:=box74609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass74609a0
private def shape74609o0 : Shape 74609:=primeShape curve74609a0 (by
  constructor
  · change Nat.Prime 74609;norm_num
  · decide +kernel) no74609a0
theorem viaConic74609 : PowerfulEuclid.Cube.Primitive.SquareGoal 74609:=squareGoal (by decide +kernel) (clearNorm 74609 74609 (by norm_num) (by decide) (by decide) [shape74609o0] (by decide +kernel))
private def curve74897a0 : Chart := ⟨74897,15044497,13921292,73866822214242299,7912333085904,286480587272484761741,17396232711620732,1863418291571,-1481420,-99949170609434153626402519,1463781,98759093912494859546522327,292806,36,5⟩
private def box74897a0 := curve74897a0.asBox
private theorem pass74897a0 : window curve74897a0 box74897a0 qs29 0 6=true := by decide +kernel
private theorem no74897a0 {u v:ℤ} : ¬ Parameters curve74897a0 u v := by
  apply misses (b:=box74897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass74897a0
private def shape74897o0 : Shape 74897:=primeShape curve74897a0 (by
  constructor
  · change Nat.Prime 74897;norm_num
  · decide +kernel) no74897a0
theorem viaConic74897 : PowerfulEuclid.Cube.Primitive.SquareGoal 74897:=squareGoal (by decide +kernel) (clearNorm 74897 74897 (by norm_num) (by decide) (by decide) [shape74897o0] (by decide +kernel))
private def curve74929a0 : Chart := ⟨74929,20018817,4463740,26681722977801619,553784683493151,118800807143532504900,8636514415522879,179252644443670,945593,36362042602835305951205705,2400561,92311704245595012748119242,292712,13,11⟩
private def box74929a0 := curve74929a0.asBox
private theorem pass74929a0 : window curve74929a0 box74929a0 qs29 0 12=true := by decide +kernel
private theorem no74929a0 {u v:ℤ} : ¬ Parameters curve74929a0 u v := by
  apply misses (b:=box74929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass74929a0
private def shape74929o0 : Shape 74929:=primeShape curve74929a0 (by
  constructor
  · change Nat.Prime 74929;norm_num
  · decide +kernel) no74929a0
theorem viaConic74929 : PowerfulEuclid.Cube.Primitive.SquareGoal 74929:=squareGoal (by decide +kernel) (clearNorm 74929 74929 (by norm_num) (by decide) (by decide) [shape74929o0] (by decide +kernel))
private def ws : Array ℕ:=#[269,3,5,0,3,0,0,3,7,11,3,19,5,3,13,7,3,5,131,3,11,29,3,103,0,3,0,5,3,7,19,3]
private def accepted : List ℕ:=[74561,74593,74609,74897,74929]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4657+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4657 {b : ℕ} (lo : 74513≤b) (hi : b<75025) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4657,by omega⟩
  have eq : 16*(4657+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic74561
  · exact viaConic74593
  · exact viaConic74609
  · exact viaConic74897
  · exact viaConic74929
#print axioms conicRange4657
end PrimeQuartic191889.AllSmall
