import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape117569o0 : Shape 117569:=badShape 117569 89 12259897 38402980 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve117569a0 : Chart := ⟨117569,35003540,19996153,4280066582820292920680817500607162758231292,389595748720075555204138160556474288907247,23858516099282207854008765781241546724712035734,1942743603747465695459323172938135353060025,176839456636301347481878812074999278293778,9667799298828502409,104697429091665865325261821291739380242748110777155783142300052564,19862424511743265989,215100119233835962952223406629237995373344259973522357539874103755,208789,23,4⟩
private def box117569a0 := curve117569a0.asBox
private theorem pass117569a0 : window curve117569a0 box117569a0 qs29 0 5=true := by decide +kernel
private theorem no117569a0 {u v:ℤ} : ¬ Parameters curve117569a0 u v := by
  apply misses (b:=box117569a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117569a0
private def curve117569a1 : Chart := ⟨117569,35003540,19996153,777968540016956540667747727159410801720667290554227350484637356970,70815074944196264875640004551771212099505080675536087988229753267,4336655651861144158283693182326953007992558688342764699866020454851800,-51081297032860281285413535787915249343964944902244427205611015743,-4649707143106208595596895371113552042419790095322687045029439854,2062138351290446021285693459097,-587181844818254971813131364869551293385959141721305110358654673111906942820431618418566848486224989,26790648807813385639307517130499,-7628480688992425953913096303762693354836392200237025308546298856193223945330299114991211981476637830,208789,36,2⟩
private def box117569a1 := curve117569a1.asBox
private theorem pass117569a1 : window curve117569a1 box117569a1 qs29 0 3=true := by decide +kernel
private theorem no117569a1 {u v:ℤ} : ¬ Parameters curve117569a1 u v := by
  apply misses (b:=box117569a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117569a1
private def shape117569o1 : Shape 117569:=doubleShape curve117569a0 curve117569a1 89 1321 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no117569a0 no117569a1
theorem viaConic117569 : PowerfulEuclid.Cube.Primitive.SquareGoal 117569:=squareGoal (by decide +kernel) (clearNorm 117569 89 (by norm_num) (by decide) (by decide) [shape117569o0,shape117569o1] (by decide +kernel))
private def curve117617a0 : Chart := ⟨117617,29047007,27988508,241946004214325967082596697,11409212472443273353334843,1241792709486584977638778452272,15350860317948341092382502,723885594106043784706171,118022485295,9298826131027847711784181463799753284812,79479190652,6262053989631347908535134407831188924415,208725,15,7⟩
private def box117617a0 := curve117617a0.asBox
private theorem pass117617a0 : window curve117617a0 box117617a0 qs29 0 8=true := by decide +kernel
private theorem no117617a0 {u v:ℤ} : ¬ Parameters curve117617a0 u v := by
  apply misses (b:=box117617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117617a0
private def shape117617o0 : Shape 117617:=primeShape curve117617a0 (by
  constructor
  · change Nat.Prime 117617;norm_num
  · decide +kernel) no117617a0
theorem viaConic117617 : PowerfulEuclid.Cube.Primitive.SquareGoal 117617:=squareGoal (by decide +kernel) (clearNorm 117617 117617 (by norm_num) (by decide) (by decide) [shape117617o0] (by decide +kernel))
private def curve117809a0 : Chart := ⟨117809,37050820,16195777,3960745664875546,609362776352655,22120106893745830360,1360205013246701,209268247297786,-144287,-1096078958556685342737562,-1933112,-14684922326567404660642289,208470,35,2⟩
private def box117809a0 := curve117809a0.asBox
private theorem pass117809a0 : window curve117809a0 box117809a0 qs29 0 3=true := by decide +kernel
private theorem no117809a0 {u v:ℤ} : ¬ Parameters curve117809a0 u v := by
  apply misses (b:=box117809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117809a0
private def shape117809o0 : Shape 117809:=primeShape curve117809a0 (by
  constructor
  · change Nat.Prime 117809;norm_num
  · decide +kernel) no117809a0
theorem viaConic117809 : PowerfulEuclid.Cube.Primitive.SquareGoal 117809:=squareGoal (by decide +kernel) (clearNorm 117809 117809 (by norm_num) (by decide) (by decide) [shape117809o0] (by decide +kernel))
private def curve117841a0 : Chart := ⟨117841,38704600,11762361,2280807191,894712500,11061416158760,-364689752,-143060089,311,-550054987521683,-321,567741643069004,208428,14,9⟩
private def box117841a0 := curve117841a0.asBox
private theorem pass117841a0 : window curve117841a0 box117841a0 qs29 0 10=true := by decide +kernel
private theorem no117841a0 {u v:ℤ} : ¬ Parameters curve117841a0 u v := by
  apply misses (b:=box117841a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117841a0
private def shape117841o0 : Shape 117841:=primeShape curve117841a0 (by
  constructor
  · change Nat.Prime 117841;norm_num
  · decide +kernel) no117841a0
theorem viaConic117841 : PowerfulEuclid.Cube.Primitive.SquareGoal 117841:=squareGoal (by decide +kernel) (clearNorm 117841 117841 (by norm_num) (by decide) (by decide) [shape117841o0] (by decide +kernel))
private def curve117889a0 : Chart := ⟨117889,40432537,1899900,37060057691416842214183,11573174891141202349008,220197115901115980450041795,-14158445758080342332783,-4421422392522336792761,-1377041987,115842600717909032220687292663770659,-2309068996,194248657817963170246568565451513049,208364,11,8⟩
private def box117889a0 := curve117889a0.asBox
private theorem pass117889a0 : window curve117889a0 box117889a0 qs29 0 9=true := by decide +kernel
private theorem no117889a0 {u v:ℤ} : ¬ Parameters curve117889a0 u v := by
  apply misses (b:=box117889a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117889a0
private def shape117889o0 : Shape 117889:=primeShape curve117889a0 (by
  constructor
  · change Nat.Prime 117889;norm_num
  · decide +kernel) no117889a0
theorem viaConic117889 : PowerfulEuclid.Cube.Primitive.SquareGoal 117889:=squareGoal (by decide +kernel) (clearNorm 117889 117889 (by norm_num) (by decide) (by decide) [shape117889o0] (by decide +kernel))
private def curve117937a0 : Chart := ⟨117937,32851728,23688937,3720573,362752,19659327636,1149602,112085,1,6074441321,-71,-431285333790,208300,230,0⟩
private def box117937a0 := curve117937a0.asBox
private theorem pass117937a0 : window curve117937a0 box117937a0 qs29 0 1=true := by decide +kernel
private theorem no117937a0 {u v:ℤ} : ¬ Parameters curve117937a0 u v := by
  apply misses (b:=box117937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤0 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass117937a0
private def shape117937o0 : Shape 117937:=primeShape curve117937a0 (by
  constructor
  · change Nat.Prime 117937;norm_num
  · decide +kernel) no117937a0
theorem viaConic117937 : PowerfulEuclid.Cube.Primitive.SquareGoal 117937:=squareGoal (by decide +kernel) (clearNorm 117937 117937 (by norm_num) (by decide) (by decide) [shape117937o0] (by decide +kernel))
private def ws : Array ℕ:=#[31,3,19,0,3,11,0,3,7,5,3,37,53,3,5,7,3,13,0,3,0,19,3,0,5,3,0,11,3,5,13,3]
private def accepted : List ℕ:=[117569,117617,117809,117841,117889,117937]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7345+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7345 {b : ℕ} (lo : 117521≤b) (hi : b<118033) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7345,by omega⟩
  have eq : 16*(7345+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic117569
  · exact viaConic117617
  · exact viaConic117809
  · exact viaConic117841
  · exact viaConic117889
  · exact viaConic117937
#print axioms conicRange7345
end PrimeQuartic191889.AllSmall
