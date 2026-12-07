import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve142097a0 : Chart := ⟨142097,53519528,2195417,3561342973547824399,986144630002769036,24725080315339755388208,-85351520904494434,-23634046096573177,3924995,-2325810265060622504068611822,-20836308,12346843507409504767905398365,181129,8,7⟩
private def box142097a0 := curve142097a0.asBox
private theorem pass142097a0 : window curve142097a0 box142097a0 qs29 0 8=true := by decide +kernel
private theorem no142097a0 {u v:ℤ} : ¬ Parameters curve142097a0 u v := by
  apply misses (b:=box142097a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142097a0
private def shape142097o0 : Shape 142097:=primeShape curve142097a0 (by
  constructor
  · change Nat.Prime 142097;norm_num
  · decide +kernel) no142097a0
theorem viaConic142097 : PowerfulEuclid.Cube.Primitive.SquareGoal 142097:=squareGoal (by decide +kernel) (clearNorm 142097 142097 (by norm_num) (by decide) (by decide) [shape142097o0] (by decide +kernel))
private def curve142193a0 : Chart := ⟨142193,53510249,3410584,27717864225072381,6473045027735888,194022964621328798023,-11586680647085288,-2705876071170603,1484516,-120402995812127521758485431,-1678507,136136809095777162498935751,181037,9,7⟩
private def box142193a0 := curve142193a0.asBox
private theorem pass142193a0 : window curve142193a0 box142193a0 qs29 0 8=true := by decide +kernel
private theorem no142193a0 {u v:ℤ} : ¬ Parameters curve142193a0 u v := by
  apply misses (b:=box142193a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142193a0
private def shape142193o0 : Shape 142193:=primeShape curve142193a0 (by
  constructor
  · change Nat.Prime 142193;norm_num
  · decide +kernel) no142193a0
theorem viaConic142193 : PowerfulEuclid.Cube.Primitive.SquareGoal 142193:=squareGoal (by decide +kernel) (clearNorm 142193 142193 (by norm_num) (by decide) (by decide) [shape142193o0] (by decide +kernel))
private def curve142273a0 : Chart := ⟨142273,53663284,293319,9525309623496889244491583280017573242925184091,6078463223176187613076266329756721945794414280,53406459167838504068347341876629737793599102219342,-3993753286056365263304474067043358926675021419,-2548566233673841561207775568782018645773371509,-568189162555413322415,12722980530118060911432093161939323159387370246552556380730018593351981,653034365864578687259,-14622847583057743589634701940703807508612537713157467420077356306028352,180961,13,8⟩
private def box142273a0 := curve142273a0.asBox
private theorem pass142273a0 : window curve142273a0 box142273a0 qs29 0 9=true := by decide +kernel
private theorem no142273a0 {u v:ℤ} : ¬ Parameters curve142273a0 u v := by
  apply misses (b:=box142273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142273a0
private def curve142273a1 : Chart := ⟨142273,53663284,293319,3270041743669609849402982546777254643766261611310054756398434067,2086738306481915271204862616040859809847054080640991423317662120,18334453974969615724086635758462677500574465031862201349461018045234,462239442383043981458844122194122150124736457120444976217407368,294972610993370270749249477942764336972661180784990186150257883,272575556987847310682025106693,706429119295908690425022482557021758098434850815974663161268438869550032273820195739013088672809,23706798804925051695592909006,61440479792673309959886418539279703538245801881332122418660268481535879653095765626372899956121,180961,22,4⟩
private def box142273a1 := curve142273a1.asBox
private theorem pass142273a1 : window curve142273a1 box142273a1 qs29 0 5=true := by decide +kernel
private theorem no142273a1 {u v:ℤ} : ¬ Parameters curve142273a1 u v := by
  apply misses (b:=box142273a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142273a1
private def shape142273o0 : Shape 142273:=doubleShape curve142273a0 curve142273a1 17 8369 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no142273a0 no142273a1
private def shape142273o1 : Shape 142273:=badShape 142273 17 5114916 53419769 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic142273 : PowerfulEuclid.Cube.Primitive.SquareGoal 142273:=squareGoal (by decide +kernel) (clearNorm 142273 17 (by norm_num) (by decide) (by decide) [shape142273o0,shape142273o1] (by decide +kernel))
private def curve142369a0 : Chart := ⟨142369,42491503,32865480,1278383578570922260633973,142309234636167363147,8332490565847409448969830060,29370784533792359560648,3269545962363039509,6769603357,1295962449251027908846048413771083916,-12029759025,-2302958555735462342386632127337742193,180870,12,6⟩
private def box142369a0 := curve142369a0.asBox
private theorem pass142369a0 : window curve142369a0 box142369a0 qs29 0 7=true := by decide +kernel
private theorem no142369a0 {u v:ℤ} : ¬ Parameters curve142369a0 u v := by
  apply misses (b:=box142369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142369a0
private def shape142369o0 : Shape 142369:=primeShape curve142369a0 (by
  constructor
  · change Nat.Prime 142369;norm_num
  · decide +kernel) no142369a0
theorem viaConic142369 : PowerfulEuclid.Cube.Primitive.SquareGoal 142369:=squareGoal (by decide +kernel) (clearNorm 142369 142369 (by norm_num) (by decide) (by decide) [shape142369o0] (by decide +kernel))
private def curve142433a0 : Chart := ⟨142433,40904719,34876424,109150887152118294706835,6768838911447518694019,658730690077301469839193764,14901201643614376336756,924077083973249629519,933669358,83964368366001535897451434864766393,3377227841,303712229675250909199950317712672683,180809,9,8⟩
private def box142433a0 := curve142433a0.asBox
private theorem pass142433a0 : window curve142433a0 box142433a0 qs29 0 9=true := by decide +kernel
private theorem no142433a0 {u v:ℤ} : ¬ Parameters curve142433a0 u v := by
  apply misses (b:=box142433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142433a0
private def shape142433o0 : Shape 142433:=primeShape curve142433a0 (by
  constructor
  · change Nat.Prime 142433;norm_num
  · decide +kernel) no142433a0
theorem viaConic142433 : PowerfulEuclid.Cube.Primitive.SquareGoal 142433:=squareGoal (by decide +kernel) (clearNorm 142433 142433 (by norm_num) (by decide) (by decide) [shape142433o0] (by decide +kernel))
private def curve142529a0 : Chart := ⟨142529,53130233,8519740,26043560743791661368183,76478426271378064843,189742555170455714930241440,10852187419129011768311,31868077625095199378,-660493312,-52221590247218322769430654707360629,-2037690589,-161109039343869934197960905295733415,180717,8,7⟩
private def box142529a0 := curve142529a0.asBox
private theorem pass142529a0 : window curve142529a0 box142529a0 qs29 0 8=true := by decide +kernel
private theorem no142529a0 {u v:ℤ} : ¬ Parameters curve142529a0 u v := by
  apply misses (b:=box142529a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass142529a0
private def shape142529o0 : Shape 142529:=primeShape curve142529a0 (by
  constructor
  · change Nat.Prime 142529;norm_num
  · decide +kernel) no142529a0
theorem viaConic142529 : PowerfulEuclid.Cube.Primitive.SquareGoal 142529:=squareGoal (by decide +kernel) (clearNorm 142529 142529 (by norm_num) (by decide) (by decide) [shape142529o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,13,5,3,7,0,3,5,11,3,0,7,3,31,13,3,0,5,3,11,0,3,5,19,3,7,0,3,37,23,3]
private def accepted : List ℕ:=[142097,142193,142273,142369,142433,142529]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8881+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8881 {b : ℕ} (lo : 142097≤b) (hi : b<142609) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8881,by omega⟩
  have eq : 16*(8881+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic142097
  · exact viaConic142193
  · exact viaConic142273
  · exact viaConic142369
  · exact viaConic142433
  · exact viaConic142529
#print axioms conicRange8881
end PrimeQuartic191889.AllSmall
