import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve56081a0 : Chart := ⟨56081,12578020,4262929,896178644621506837,93315791839495680,3046200610945067720690,-201798415079799875,-21012528035724227,-8834071,6059580321128824457988833601,6546565,-4490504598048931538790402346,363761,27,10⟩
private def box56081a0 := curve56081a0.asBox
private theorem pass56081a0 : window curve56081a0 box56081a0 qs29 0 11=true := by decide +kernel
private theorem no56081a0 {u v:ℤ} : ¬ Parameters curve56081a0 u v := by
  apply misses (b:=box56081a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56081a0
private def shape56081o0 : Shape 56081:=primeShape curve56081a0 (by
  constructor
  · change Nat.Prime 56081;norm_num
  · decide +kernel) no56081a0
theorem viaConic56081 : PowerfulEuclid.Cube.Primitive.SquareGoal 56081:=squareGoal (by decide +kernel) (clearNorm 56081 56081 (by norm_num) (by decide) (by decide) [shape56081o0] (by decide +kernel))
private def curve56113a0 : Chart := ⟨56113,9314424,9482761,6162853815643,1230117520500,13996292665157376,1318142242038,263103736507,1079,3230091845803320102,-210780,-630990509043951632159,363605,141,3⟩
private def box56113a0 := curve56113a0.asBox
private theorem pass56113a0 : window curve56113a0 box56113a0 qs29 0 4=true := by decide +kernel
private theorem no56113a0 {u v:ℤ} : ¬ Parameters curve56113a0 u v := by
  apply misses (b:=box56113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56113a0
private def shape56113o0 : Shape 56113:=primeShape curve56113a0 (by
  constructor
  · change Nat.Prime 56113;norm_num
  · decide +kernel) no56113a0
theorem viaConic56113 : PowerfulEuclid.Cube.Primitive.SquareGoal 56113:=squareGoal (by decide +kernel) (clearNorm 56113 56113 (by norm_num) (by decide) (by decide) [shape56113o0] (by decide +kernel))
private def curve56209a0 : Chart := ⟨56209,9862255,8962452,155810543911,17923748661,431506470406804,18894839449,2173577890,4945,258761685084426499,1251,65462258451085450,363139,22,16⟩
private def box56209a0 := curve56209a0.asBox
private theorem pass56209a0 : window curve56209a0 box56209a0 qs29 0 17=true := by decide +kernel
private theorem no56209a0 {u v:ℤ} : ¬ Parameters curve56209a0 u v := by
  apply misses (b:=box56209a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56209a0
private def shape56209o0 : Shape 56209:=primeShape curve56209a0 (by
  constructor
  · change Nat.Prime 56209;norm_num
  · decide +kernel) no56209a0
theorem viaConic56209 : PowerfulEuclid.Cube.Primitive.SquareGoal 56209:=squareGoal (by decide +kernel) (clearNorm 56209 56209 (by norm_num) (by decide) (by decide) [shape56209o0] (by decide +kernel))
private def curve56321a0 : Chart := ⟨56321,12701756,4161575,924684968861881590569458022965575,94939423012879391522294764454332,3164706915790029498078915373148148466,-195897932273683078852578745718143,-20113268070498514130854696271653,-101187989521708,67841980411359121895336596308306389065783890408139,537102086310591,-360102709724913759457090237845186504028820533293431,362598,19,14⟩
private def box56321a0 := curve56321a0.asBox
private theorem pass56321a0 : window curve56321a0 box56321a0 qs29 0 15=true := by decide +kernel
private theorem no56321a0 {u v:ℤ} : ¬ Parameters curve56321a0 u v := by
  apply misses (b:=box56321a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56321a0
private def curve56321a1 : Chart := ⟨56321,12701756,4161575,315324565149723638173191194995896096128479958369767,32375060986041118284200874133397867421792330692492,1079188984010115021415497546908619217333425952472635450,-131208345269823370591633448148240413553996692193037,-13471447040515467762618169509969848489811143380909,40791679817687324429921,-18317776113507625813122261528187926459807028712991354264354093591815507880827,962439992085113035130330,-432190102895857341870459300848705405267743871844589109797144698730608143708191,362598,71,3⟩
private def box56321a1 := curve56321a1.asBox
private theorem pass56321a1 : window curve56321a1 box56321a1 qs29 0 4=true := by decide +kernel
private theorem no56321a1 {u v:ℤ} : ¬ Parameters curve56321a1 u v := by
  apply misses (b:=box56321a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56321a1
private def shape56321o0 : Shape 56321:=doubleShape curve56321a0 curve56321a1 17 3313 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no56321a0 no56321a1
private def curve56321a2 : Chart := ⟨56321,12217831,5420140,240651198630107753850339800024,100860637730181760393594788225,565829522489421779761369736265659,11328323411901339370612170223,4747875473889992647654617674,4494412662627,119711578880808139035170304962137594188175169,-1333646251102,-35522527718799512994229093308274243429289557,362598,31,15⟩
private def box56321a2 := curve56321a2.asBox
private theorem pass56321a2 : window curve56321a2 box56321a2 qs29 0 16=true := by decide +kernel
private theorem no56321a2 {u v:ℤ} : ¬ Parameters curve56321a2 u v := by
  apply misses (b:=box56321a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56321a2
private def curve56321a3 : Chart := ⟨56321,12217831,5420140,49803448614968220976035336691328186662432,20870316772639181145366238984159081533225,117113825520311713971856442551993427979196237,-13920249371677995241769335541466447806745,-5833331265613134577284961125327581126432,-1353771642449043665,44314023045034782015952054771191272477813304608659512705946247,-587539418334886428,19232368671024588642256887866036611247777444955828028564498771,362598,47,10⟩
private def box56321a3 := curve56321a3.asBox
private theorem pass56321a3 : window curve56321a3 box56321a3 qs29 0 11=true := by decide +kernel
private theorem no56321a3 {u v:ℤ} : ¬ Parameters curve56321a3 u v := by
  apply misses (b:=box56321a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56321a3
private def shape56321o1 : Shape 56321:=doubleShape curve56321a2 curve56321a3 17 3313 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no56321a2 no56321a3
theorem viaConic56321 : PowerfulEuclid.Cube.Primitive.SquareGoal 56321:=squareGoal (by decide +kernel) (clearNorm 56321 17 (by norm_num) (by decide) (by decide) [shape56321o0,shape56321o1] (by decide +kernel))
private def curve56369a0 : Chart := ⟨56369,12326015,5213428,1466695176048104536,2911237584980179,5145000733402290020819,-629995177467323379,-1250474992316315,-1370740,3029269335706248503923518707,25333843,-55986572038093579903835378650,362366,22,12⟩
private def box56369a0 := curve56369a0.asBox
private theorem pass56369a0 : window curve56369a0 box56369a0 qs29 0 13=true := by decide +kernel
private theorem no56369a0 {u v:ℤ} : ¬ Parameters curve56369a0 u v := by
  apply misses (b:=box56369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56369a0
private def shape56369o0 : Shape 56369:=primeShape curve56369a0 (by
  constructor
  · change Nat.Prime 56369;norm_num
  · decide +kernel) no56369a0
theorem viaConic56369 : PowerfulEuclid.Cube.Primitive.SquareGoal 56369:=squareGoal (by decide +kernel) (clearNorm 56369 56369 (by norm_num) (by decide) (by decide) [shape56369o0] (by decide +kernel))
private def curve56401a0 : Chart := ⟨56401,11103524,7491825,68878207433,762156250,227781453392856,-7889492986,-87299403,-1391,36292154252983029,-5427,141594192042371602,362212,33,9⟩
private def box56401a0 := curve56401a0.asBox
private theorem pass56401a0 : window curve56401a0 box56401a0 qs29 0 10=true := by decide +kernel
private theorem no56401a0 {u v:ℤ} : ¬ Parameters curve56401a0 u v := by
  apply misses (b:=box56401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56401a0
private def shape56401o0 : Shape 56401:=primeShape curve56401a0 (by
  constructor
  · change Nat.Prime 56401;norm_num
  · decide +kernel) no56401a0
theorem viaConic56401 : PowerfulEuclid.Cube.Primitive.SquareGoal 56401:=squareGoal (by decide +kernel) (clearNorm 56401 56401 (by norm_num) (by decide) (by decide) [shape56401o0] (by decide +kernel))
private def curve56417a0 : Chart := ⟨56417,11398673,7045472,914979216734782353,13221458293509232,3061105142584203666809,255395915820218507,3690473387362625,-1498192,-1280113386668919218792503415,18632359,15920210614608219124479018802,362135,21,13⟩
private def box56417a0 := curve56417a0.asBox
private theorem pass56417a0 : window curve56417a0 box56417a0 qs29 0 14=true := by decide +kernel
private theorem no56417a0 {u v:ℤ} : ¬ Parameters curve56417a0 u v := by
  apply misses (b:=box56417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass56417a0
private def shape56417o0 : Shape 56417:=primeShape curve56417a0 (by
  constructor
  · change Nat.Prime 56417;norm_num
  · decide +kernel) no56417a0
theorem viaConic56417 : PowerfulEuclid.Cube.Primitive.SquareGoal 56417:=squareGoal (by decide +kernel) (clearNorm 56417 56417 (by norm_num) (by decide) (by decide) [shape56417o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,0,37,3,7,11,3,0,5,3,101,7,3,5,0,3,11,0,3,0,0,3,19,5,3,7,31,3,5,163,3]
private def accepted : List ℕ:=[56081,56113,56209,56321,56369,56401,56417]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3505+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3505 {b : ℕ} (lo : 56081≤b) (hi : b<56593) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3505,by omega⟩
  have eq : 16*(3505+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic56081
  · exact viaConic56113
  · exact viaConic56209
  · exact viaConic56321
  · exact viaConic56369
  · exact viaConic56401
  · exact viaConic56417
#print axioms conicRange3505
end PrimeQuartic191889.AllSmall
