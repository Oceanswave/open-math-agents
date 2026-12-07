import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve15649a0 : Chart := ⟨15649,1934668,298935,2092759811983,248604387732,2835935912378170,693951440876,82436298751,8516,8008326297344905801,62613,58880382157780247407,947465,79,21⟩
private def box15649a0 := curve15649a0.asBox
private theorem pass15649a0 : window curve15649a0 box15649a0 qs29 0 22=true := by decide +kernel
private theorem no15649a0 {u v:ℤ} : ¬ Parameters curve15649a0 u v := by
  apply misses (b:=box15649a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15649a0
private def shape15649o0 : Shape 15649:=primeShape curve15649a0 (by
  constructor
  · change Nat.Prime 15649;norm_num
  · decide +kernel) no15649a0
theorem viaConic15649 : PowerfulEuclid.Cube.Primitive.SquareGoal 15649:=squareGoal (by decide +kernel) (clearNorm 15649 15649 (by norm_num) (by decide) (by decide) [shape15649o0] (by decide +kernel))
private def curve15761a0 : Chart := ⟨15761,1635320,1113959,2059334257635,3753254956,2630193177397520,-424084739101,-772918793,-29308,15874484459508265915,5297,-2869085034189138957,942411,52,42⟩
private def box15761a0 := curve15761a0.asBox
private theorem pass15761a0 : window curve15761a0 box15761a0 qs29 0 43=true := by decide +kernel
private theorem no15761a0 {u v:ℤ} : ¬ Parameters curve15761a0 u v := by
  apply misses (b:=box15761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤42 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15761a0
private def shape15761o0 : Shape 15761:=primeShape curve15761a0 (by
  constructor
  · change Nat.Prime 15761;norm_num
  · decide +kernel) no15761a0
theorem viaConic15761 : PowerfulEuclid.Cube.Primitive.SquareGoal 15761:=squareGoal (by decide +kernel) (clearNorm 15761 15761 (by norm_num) (by decide) (by decide) [shape15761o0] (by decide +kernel))
private def shape15793o0 : Shape 15793:=badShape 15793 17 313264 1959831 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve15793a0 : Chart := ⟨15793,1918296,509129,164609863519464536368362795480143,34030373666360606797057888527036,209889027409745553001582189579878348,10679483902594686220976818999365,2207807114342247611782776017987,-24926312193979,-339423709787822323994707645728980228585869147433,364062387057064,4957468439273084722640847653456632783092481287109,940978,51,41⟩
private def box15793a0 := curve15793a0.asBox
private theorem pass15793a0 : window curve15793a0 box15793a0 qs29 0 42=true := by decide +kernel
private theorem no15793a0 {u v:ℤ} : ¬ Parameters curve15793a0 u v := by
  apply misses (b:=box15793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤41 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15793a0
private def curve15793a1 : Chart := ⟨15793,1918296,509129,1780261814770713691851570500750800820036401435591,368039760563867465574293287054338462712442507100,2269957661498908037824170040580858192199605117177124,-494717072360192928264319551364764170846179958105,-102274593179292038304846779761317960413798706989,-11106719607664364751455,7006104104245160065462543341572332092375530019112873734343871366301727997,-49151832354090990331918,31004911130513638518496892532365411569595179774645775431182321315244043339,940978,117,17⟩
private def box15793a1 := curve15793a1.asBox
private theorem pass15793a1 : window curve15793a1 box15793a1 qs29 0 18=true := by decide +kernel
private theorem no15793a1 {u v:ℤ} : ¬ Parameters curve15793a1 u v := by
  apply misses (b:=box15793a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15793a1
private def shape15793o1 : Shape 15793:=doubleShape curve15793a0 curve15793a1 17 929 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no15793a0 no15793a1
theorem viaConic15793 : PowerfulEuclid.Cube.Primitive.SquareGoal 15793:=squareGoal (by decide +kernel) (clearNorm 15793 17 (by norm_num) (by decide) (by decide) [shape15793o0,shape15793o1] (by decide +kernel))
private def curve15809a0 : Chart := ⟨15809,1746160,949727,5656583161091,14733020016,7464120032304676,2143132875794,5581959755,15712,44432935612764702627,-20683,-58490733660820541270,940264,170,11⟩
private def box15809a0 := curve15809a0.asBox
private theorem pass15809a0 : window curve15809a0 box15809a0 qs29 0 12=true := by decide +kernel
private theorem no15809a0 {u v:ℤ} : ¬ Parameters curve15809a0 u v := by
  apply misses (b:=box15809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15809a0
private def shape15809o0 : Shape 15809:=primeShape curve15809a0 (by
  constructor
  · change Nat.Prime 15809;norm_num
  · decide +kernel) no15809a0
theorem viaConic15809 : PowerfulEuclid.Cube.Primitive.SquareGoal 15809:=squareGoal (by decide +kernel) (clearNorm 15809 15809 (by norm_num) (by decide) (by decide) [shape15809o0] (by decide +kernel))
private def curve15889a0 : Chart := ⟨15889,109188,1999855,17067094,115591,4890072200,2224801,15068,43,27410396485,21,13386472702,936711,88,77⟩
private def box15889a0 := curve15889a0.asBox
private theorem pass15889a0 : window curve15889a0 box15889a0 qs29 0 78=true := by decide +kernel
private theorem no15889a0 {u v:ℤ} : ¬ Parameters curve15889a0 u v := by
  apply misses (b:=box15889a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤77 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15889a0
private def shape15889o0 : Shape 15889:=primeShape curve15889a0 (by
  constructor
  · change Nat.Prime 15889;norm_num
  · decide +kernel) no15889a0
theorem viaConic15889 : PowerfulEuclid.Cube.Primitive.SquareGoal 15889:=squareGoal (by decide +kernel) (clearNorm 15889 15889 (by norm_num) (by decide) (by decide) [shape15889o0] (by decide +kernel))
private def curve15937a0 : Chart := ⟨15937,1534572,1301113,121,4,145546,30,1,0,1,1,36076,934594,174,12⟩
private def box15937a0 := curve15937a0.asBox
private theorem pass15937a0 : window curve15937a0 box15937a0 qs29 0 13=true := by decide +kernel
private theorem no15937a0 {u v:ℤ} : ¬ Parameters curve15937a0 u v := by
  apply misses (b:=box15937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15937a0
private def shape15937o0 : Shape 15937:=primeShape curve15937a0 (by
  constructor
  · change Nat.Prime 15937;norm_num
  · decide +kernel) no15937a0
theorem viaConic15937 : PowerfulEuclid.Cube.Primitive.SquareGoal 15937:=squareGoal (by decide +kernel) (clearNorm 15937 15937 (by norm_num) (by decide) (by decide) [shape15937o0] (by decide +kernel))
private def curve16001a0 : Chart := ⟨16001,1674124,1137575,466841519875047743,23755907205850500,581965220527395043774,58786209198252528,2991421437988607,-9978854,-731279975044244887506996383,-15462261,-1133120279964773610130864466,931789,58,36⟩
private def box16001a0 := curve16001a0.asBox
private theorem pass16001a0 : window curve16001a0 box16001a0 qs29 0 37=true := by decide +kernel
private theorem no16001a0 {u v:ℤ} : ¬ Parameters curve16001a0 u v := by
  apply misses (b:=box16001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤36 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16001a0
private def shape16001o0 : Shape 16001:=primeShape curve16001a0 (by
  constructor
  · change Nat.Prime 16001;norm_num
  · decide +kernel) no16001a0
theorem viaConic16001 : PowerfulEuclid.Cube.Primitive.SquareGoal 16001:=squareGoal (by decide +kernel) (clearNorm 16001 16001 (by norm_num) (by decide) (by decide) [shape16001o0] (by decide +kernel))
private def curve16033a0 : Chart := ⟨16033,1550601,1310356,22152072490047973,84543425006625,27495143650090719252,7420571209948110,28320623538787,-2502210,-23046380164259670840708671,1360939,12534806261012222065407467,930394,69,31⟩
private def box16033a0 := curve16033a0.asBox
private theorem pass16033a0 : window curve16033a0 box16033a0 qs29 0 32=true := by decide +kernel
private theorem no16033a0 {u v:ℤ} : ¬ Parameters curve16033a0 u v := by
  apply misses (b:=box16033a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤31 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16033a0
private def shape16033o0 : Shape 16033:=primeShape curve16033a0 (by
  constructor
  · change Nat.Prime 16033;norm_num
  · decide +kernel) no16033a0
theorem viaConic16033 : PowerfulEuclid.Cube.Primitive.SquareGoal 16033:=squareGoal (by decide +kernel) (clearNorm 16033 16033 (by norm_num) (by decide) (by decide) [shape16033o0] (by decide +kernel))
private def curve16097a0 : Chart := ⟨16097,1784068,994007,6867617,1596928,7602082174,3412207,793441,-38,-143530916813,-65,-245513410338,927619,59,42⟩
private def box16097a0 := curve16097a0.asBox
private theorem pass16097a0 : window curve16097a0 box16097a0 qs29 0 43=true := by decide +kernel
private theorem no16097a0 {u v:ℤ} : ¬ Parameters curve16097a0 u v := by
  apply misses (b:=box16097a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤42 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass16097a0
private def shape16097o0 : Shape 16097:=primeShape curve16097a0 (by
  constructor
  · change Nat.Prime 16097;norm_num
  · decide +kernel) no16097a0
theorem viaConic16097 : PowerfulEuclid.Cube.Primitive.SquareGoal 16097:=squareGoal (by decide +kernel) (clearNorm 16097 16097 (by norm_num) (by decide) (by decide) [shape16097o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,5,3,11,19,3,5,0,3,0,0,3,7,101,3,0,5,3,0,7,3,5,0,3,0,11,3,13,0,3,127]
private def accepted : List ℕ:=[15649,15761,15793,15809,15889,15937,16001,16033,16097]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(977+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange977 {b : ℕ} (lo : 15633≤b) (hi : b<16145) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-977,by omega⟩
  have eq : 16*(977+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic15649
  · exact viaConic15761
  · exact viaConic15793
  · exact viaConic15809
  · exact viaConic15889
  · exact viaConic15937
  · exact viaConic16001
  · exact viaConic16033
  · exact viaConic16097
#print axioms conicRange977
end PrimeQuartic191889.AllSmall
