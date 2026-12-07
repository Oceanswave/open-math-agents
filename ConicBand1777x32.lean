import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve28433a0 : Chart := ⟨28433,4670759,1081784,5846727403626696,300683109828125,12467573768761922287,1003527409000603,51608997872706,-780067,-1669284055977690640583963,-1941117,-4153842758233904168716816,605426,32,22⟩
private def box28433a0 := curve28433a0.asBox
private theorem pass28433a0 : window curve28433a0 box28433a0 qs29 0 23=true := by decide +kernel
private theorem no28433a0 {u v:ℤ} : ¬ Parameters curve28433a0 u v := by
  apply misses (b:=box28433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass28433a0
private def shape28433o0 : Shape 28433:=primeShape curve28433a0 (by
  constructor
  · change Nat.Prime 28433;norm_num
  · decide +kernel) no28433a0
theorem viaConic28433 : PowerfulEuclid.Cube.Primitive.SquareGoal 28433:=squareGoal (by decide +kernel) (clearNorm 28433 28433 (by norm_num) (by decide) (by decide) [shape28433o0] (by decide +kernel))
private def curve28513a0 : Chart := ⟨28513,4595976,1434511,3549953311,252598500,7419792731736,-1140864363,-81178709,-793,1890933840236027,696,-1659634240610687,604151,39,19⟩
private def box28513a0 := curve28513a0.asBox
private theorem pass28513a0 : window curve28513a0 box28513a0 qs29 0 20=true := by decide +kernel
private theorem no28513a0 {u v:ℤ} : ¬ Parameters curve28513a0 u v := by
  apply misses (b:=box28513a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass28513a0
private def shape28513o0 : Shape 28513:=primeShape curve28513a0 (by
  constructor
  · change Nat.Prime 28513;norm_num
  · decide +kernel) no28513a0
theorem viaConic28513 : PowerfulEuclid.Cube.Primitive.SquareGoal 28513:=squareGoal (by decide +kernel) (clearNorm 28513 28513 (by norm_num) (by decide) (by decide) [shape28513o0] (by decide +kernel))
private def curve28657a0 : Chart := ⟨28657,4831543,435888,1790038574723287,68576122358567,3918121874979076944,528576892661423,20249705329766,345802,400084038244129065477447,704381,814950737538932323323953,601873,62,9⟩
private def box28657a0 := curve28657a0.asBox
private theorem pass28657a0 : window curve28657a0 box28657a0 qs29 0 10=true := by decide +kernel
private theorem no28657a0 {u v:ℤ} : ¬ Parameters curve28657a0 u v := by
  apply misses (b:=box28657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass28657a0
private def shape28657o0 : Shape 28657:=primeShape curve28657a0 (by
  constructor
  · change Nat.Prime 28657;norm_num
  · decide +kernel) no28657a0
theorem viaConic28657 : PowerfulEuclid.Cube.Primitive.SquareGoal 28657:=squareGoal (by decide +kernel) (clearNorm 28657 28657 (by norm_num) (by decide) (by decide) [shape28657o0] (by decide +kernel))
private def curve28753a0 : Chart := ⟨28753,4475016,1935289,820660753,10757250,1726025633262,-231677209,-3036833,289,-140820127166282,-684,333290543189401,600365,39,19⟩
private def box28753a0 := curve28753a0.asBox
private theorem pass28753a0 : window curve28753a0 box28753a0 qs29 0 20=true := by decide +kernel
private theorem no28753a0 {u v:ℤ} : ¬ Parameters curve28753a0 u v := by
  apply misses (b:=box28753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass28753a0
private def shape28753o0 : Shape 28753:=primeShape curve28753a0 (by
  constructor
  · change Nat.Prime 28753;norm_num
  · decide +kernel) no28753a0
theorem viaConic28753 : PowerfulEuclid.Cube.Primitive.SquareGoal 28753:=squareGoal (by decide +kernel) (clearNorm 28753 28753 (by norm_num) (by decide) (by decide) [shape28753o0] (by decide +kernel))
private def curve28817a0 : Chart := ⟨28817,4697017,1366832,22521994393073,4809745408,48807988661607877,-4817086813566,-1028725999,-28177,294146232565630658174,-125634,1311522439654698587821,599365,85,8⟩
private def box28817a0 := curve28817a0.asBox
private theorem pass28817a0 : window curve28817a0 box28817a0 qs29 0 9=true := by decide +kernel
private theorem no28817a0 {u v:ℤ} : ¬ Parameters curve28817a0 u v := by
  apply misses (b:=box28817a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass28817a0
private def shape28817o0 : Shape 28817:=primeShape curve28817a0 (by
  constructor
  · change Nat.Prime 28817;norm_num
  · decide +kernel) no28817a0
theorem viaConic28817 : PowerfulEuclid.Cube.Primitive.SquareGoal 28817:=squareGoal (by decide +kernel) (clearNorm 28817 28817 (by norm_num) (by decide) (by decide) [shape28817o0] (by decide +kernel))
private def curve28849a0 : Chart := ⟨28849,2101175,4426632,607459404467719754018841385086770272,90393896266112586248013040973996225,521575570789402708732262870699310458205,-190767358595486266978281134112036865,-28387419302448283574253678296560642,7003508186582620,-1147148625319347861063131874560752492509506873208388661,-2703591233259919,442838201089174829340792025343174502649195140089259633,598866,60,29⟩
private def box28849a0 := curve28849a0.asBox
private theorem pass28849a0 : window curve28849a0 box28849a0 qs29 0 30=true := by decide +kernel
private theorem no28849a0 {u v:ℤ} : ¬ Parameters curve28849a0 u v := by
  apply misses (b:=box28849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass28849a0
private def curve28849a1 : Chart := ⟨28849,2101175,4426632,38209230416652519323107084923136475120282169835811498976,5685781116048633630412987572384048961506550058910234425,32807132488900917870246851175600616057103208778210850242315,-16401550328181840037791146607268173823970925973489806089,-2440656985576304306419130102311743363491028625827923424,21060813196666040465068992,-296592400453408632042141865207902283584880648286205762915181846348626364503873342137,116894135914330478326189495,-1646181087406757035913511933511046792943539140524874727734659123219276034115612729523,598866,61,28⟩
private def box28849a1 := curve28849a1.asBox
private theorem pass28849a1 : window curve28849a1 box28849a1 qs29 0 29=true := by decide +kernel
private theorem no28849a1 {u v:ℤ} : ¬ Parameters curve28849a1 u v := by
  apply misses (b:=box28849a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤28 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass28849a1
private def shape28849o0 : Shape 28849:=doubleShape curve28849a0 curve28849a1 17 1697 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no28849a0 no28849a1
private def shape28849o1 : Shape 28849:=badShape 28849 17 2536480 4192407 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic28849 : PowerfulEuclid.Cube.Primitive.SquareGoal 28849:=squareGoal (by decide +kernel) (clearNorm 28849 17 (by norm_num) (by decide) (by decide) [shape28849o0,shape28849o1] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,5,19,3,0,47,3,13,41,3,7,5,3,0,53,3,5,7,3,0,13,3,83,0,3,0,5,3,11,29,3]
private def accepted : List ℕ:=[28433,28513,28657,28753,28817,28849]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1777+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1777 {b : ℕ} (lo : 28433≤b) (hi : b<28945) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1777,by omega⟩
  have eq : 16*(1777+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic28433
  · exact viaConic28513
  · exact viaConic28657
  · exact viaConic28753
  · exact viaConic28817
  · exact viaConic28849
#print axioms conicRange1777
end PrimeQuartic191889.AllSmall
