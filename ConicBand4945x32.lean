import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve79153a0 : Chart := ⟨79153,14889484,16559361,44072202779184385,137150382002788,169470520385545814238,20582145772622428,64050557429489,-1878223,-148650785910391581765423101,-221645,-17541955051721090701368902,280916,20,10⟩
private def box79153a0 := curve79153a0.asBox
private theorem pass79153a0 : window curve79153a0 box79153a0 qs29 0 11=true := by decide +kernel
private theorem no79153a0 {u v:ℤ} : ¬ Parameters curve79153a0 u v := by
  apply misses (b:=box79153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79153a0
private def shape79153o0 : Shape 79153:=primeShape curve79153a0 (by
  constructor
  · change Nat.Prime 79153;norm_num
  · decide +kernel) no79153a0
theorem viaConic79153 : PowerfulEuclid.Cube.Primitive.SquareGoal 79153:=squareGoal (by decide +kernel) (clearNorm 79153 79153 (by norm_num) (by decide) (by decide) [shape79153o0] (by decide +kernel))
private def curve79169a0 : Chart := ⟨79169,19750700,10301447,9819317589768998135157238390773241166903,3733520913386399373019430556020555604100,29558740626443243402399013721272648754865990,998909228473805065222767025767939164845,379807299334877748638679158070923694067,811942160536238270,2441494432230396672617616475510103319430868207405134310647033,345550760862032647,1039064479839849471898403159883187507721424941149762553168505,280874,23,12⟩
private def box79169a0 := curve79169a0.asBox
private theorem pass79169a0 : window curve79169a0 box79169a0 qs29 0 13=true := by decide +kernel
private theorem no79169a0 {u v:ℤ} : ¬ Parameters curve79169a0 u v := by
  apply misses (b:=box79169a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79169a0
private def curve79169a1 : Chart := ⟨79169,19750700,10301447,16389052928660029481812949990635705243575274350178465919439,6231479049972520761195298638163811941911046639642677629300,49335380008418386748358293316603306387087640778886491571387470,-2109130416096890943397969406620278233287342020140482156130,-801937858079891775222311281276106655274964060068619608041,-470333732639575303715349126,2986167623313129271018848143213500402064788471695912286851179202038866821671967912088469,1345596067348385780927191967,-8543243087887167113337064435141710322277356412089032201648109911938772254092370538994647,280874,18,15⟩
private def box79169a1 := curve79169a1.asBox
private theorem pass79169a1 : window curve79169a1 box79169a1 qs29 0 16=true := by decide +kernel
private theorem no79169a1 {u v:ℤ} : ¬ Parameters curve79169a1 u v := by
  apply misses (b:=box79169a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79169a1
private def shape79169o0 : Shape 79169:=doubleShape curve79169a0 curve79169a1 17 4657 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no79169a0 no79169a1
private def curve79169a2 : Chart := ⟨79169,18612295,12238972,7451765538434078831684461078455664688523293,1081430624949352438532133063545827590435993,28539349837850565427686689310072338517292135988,618091285195658698186026704712339570145165,89699929684764697467399068835616236989822,-25120535699209770099,-59465682825909917257351902939988087087385661522529593672485108119,24170128699109094097,57215866106225503585489599403751594838192778899055303849392212258,280874,20,10⟩
private def box79169a2 := curve79169a2.asBox
private theorem pass79169a2 : window curve79169a2 box79169a2 qs29 0 11=true := by decide +kernel
private theorem no79169a2 {u v:ℤ} : ¬ Parameters curve79169a2 u v := by
  apply misses (b:=box79169a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79169a2
private def curve79169a3 : Chart := ⟨79169,18612295,12238972,5009326234779091611738218734452101471617983999723850294982131,726973865483739528781393657294424148546954705787752840024369,19185106286378365735597152090199657937730770482481701827494064772,1982788843320964376906582233236428685906093084298658356057772,287750408400111063696677079432834241557986332940438080387999,10179660134182373575360369333,77302695616592648460625772741723210577119075558660758313624652064870686584885981464293925360,36417585920874528525762314304,276549268091904480335277623410813242013979443801638400238700881642639822553857905174907715683,280874,26,8⟩
private def box79169a3 := curve79169a3.asBox
private theorem pass79169a3 : window curve79169a3 box79169a3 qs29 0 9=true := by decide +kernel
private theorem no79169a3 {u v:ℤ} : ¬ Parameters curve79169a3 u v := by
  apply misses (b:=box79169a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79169a3
private def shape79169o1 : Shape 79169:=doubleShape curve79169a2 curve79169a3 17 4657 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no79169a2 no79169a3
theorem viaConic79169 : PowerfulEuclid.Cube.Primitive.SquareGoal 79169:=squareGoal (by decide +kernel) (clearNorm 79169 17 (by norm_num) (by decide) (by decide) [shape79169o0,shape79169o1] (by decide +kernel))
private def curve79201a0 : Chart := ⟨79201,18519876,12402665,1616983955649718,30139345042173,6870010793588620260,43367759954753,808341898765,-382253,-70431932010973305314270,529736,97606375713898791805323,280789,14,12⟩
private def box79201a0 := curve79201a0.asBox
private theorem pass79201a0 : window curve79201a0 box79201a0 qs29 0 13=true := by decide +kernel
private theorem no79201a0 {u v:ℤ} : ¬ Parameters curve79201a0 u v := by
  apply misses (b:=box79201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79201a0
private def shape79201o0 : Shape 79201:=primeShape curve79201a0 (by
  constructor
  · change Nat.Prime 79201;norm_num
  · decide +kernel) no79201a0
theorem viaConic79201 : PowerfulEuclid.Cube.Primitive.SquareGoal 79201:=squareGoal (by decide +kernel) (clearNorm 79201 79201 (by norm_num) (by decide) (by decide) [shape79201o0] (by decide +kernel))
private def curve79393a0 : Chart := ⟨79393,18087561,13163356,4722894258210653311,9604791978768000,20056428976187670613059,1089279467945239349,2215231196033791,9342835,43217872545604535015398115361,-48566129,-224656089201552658325106015142,280279,30,5⟩
private def box79393a0 := curve79393a0.asBox
private theorem pass79393a0 : window curve79393a0 box79393a0 qs29 0 6=true := by decide +kernel
private theorem no79393a0 {u v:ℤ} : ¬ Parameters curve79393a0 u v := by
  apply misses (b:=box79393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79393a0
private def shape79393o0 : Shape 79393:=primeShape curve79393a0 (by
  constructor
  · change Nat.Prime 79393;norm_num
  · decide +kernel) no79393a0
theorem viaConic79393 : PowerfulEuclid.Cube.Primitive.SquareGoal 79393:=squareGoal (by decide +kernel) (clearNorm 79393 79393 (by norm_num) (by decide) (by decide) [shape79393o0] (by decide +kernel))
private def shape79441o0 : Shape 79441:=badShape 79441 17 9276920 20378439 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape79441o1 : Shape 79441:=badShape 79441 17 11282905 19340064 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic79441 : PowerfulEuclid.Cube.Primitive.SquareGoal 79441:=squareGoal (by decide +kernel) (clearNorm 79441 17 (by norm_num) (by decide) (by decide) [shape79441o0,shape79441o1] (by decide +kernel))
private def curve79537a0 : Chart := ⟨79537,21702473,5671368,1802183611,169680901,8148208708692,-209783860,-19751769,-43,40785297666757,-727,689556079156566,279899,15,10⟩
private def box79537a0 := curve79537a0.asBox
private theorem pass79537a0 : window curve79537a0 box79537a0 qs29 0 11=true := by decide +kernel
private theorem no79537a0 {u v:ℤ} : ¬ Parameters curve79537a0 u v := by
  apply misses (b:=box79537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79537a0
private def shape79537o0 : Shape 79537:=primeShape curve79537a0 (by
  constructor
  · change Nat.Prime 79537;norm_num
  · decide +kernel) no79537a0
theorem viaConic79537 : PowerfulEuclid.Cube.Primitive.SquareGoal 79537:=squareGoal (by decide +kernel) (clearNorm 79537 79537 (by norm_num) (by decide) (by decide) [shape79537o0] (by decide +kernel))
private def curve79601a0 : Chart := ⟨79601,15999401,15760600,10824314391797823,1420638713268625,36845308329110868452,2107244475281258,276565606979637,-444772,-3190319366464711297850035,-1558979,-11182450549071859636872262,279730,18,13⟩
private def box79601a0 := curve79601a0.asBox
private theorem pass79601a0 : window curve79601a0 box79601a0 qs29 0 14=true := by decide +kernel
private theorem no79601a0 {u v:ℤ} : ¬ Parameters curve79601a0 u v := by
  apply misses (b:=box79601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass79601a0
private def shape79601o0 : Shape 79601:=primeShape curve79601a0 (by
  constructor
  · change Nat.Prime 79601;norm_num
  · decide +kernel) no79601a0
theorem viaConic79601 : PowerfulEuclid.Cube.Primitive.SquareGoal 79601:=squareGoal (by decide +kernel) (clearNorm 79601 79601 (by norm_num) (by decide) (by decide) [shape79601o0] (by decide +kernel))
private def ws : Array ℕ:=#[7,3,0,0,3,0,37,3,19,5,3,179,13,3,5,61,3,0,11,3,0,7,3,29,5,3,0,19,3,5,0,3]
private def accepted : List ℕ:=[79153,79169,79201,79393,79441,79537,79601]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4945+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4945 {b : ℕ} (lo : 79121≤b) (hi : b<79633) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4945,by omega⟩
  have eq : 16*(4945+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic79153
  · exact viaConic79169
  · exact viaConic79201
  · exact viaConic79393
  · exact viaConic79441
  · exact viaConic79537
  · exact viaConic79601
#print axioms conicRange4945
end PrimeQuartic191889.AllSmall
