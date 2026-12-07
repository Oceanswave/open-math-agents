import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve65809a0 : Chart := ⟨65809,15981615,5440148,2310929936423,1251266445,9236703154688880,856226938191,463609052,14972,51238795714571084009,-8053,-27559846506107463233,322637,22,9⟩
private def box65809a0 := curve65809a0.asBox
private theorem pass65809a0 : window curve65809a0 box65809a0 qs29 0 10=true := by decide +kernel
private theorem no65809a0 {u v:ℤ} : ¬ Parameters curve65809a0 u v := by
  apply misses (b:=box65809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65809a0
private def shape65809o0 : Shape 65809:=primeShape curve65809a0 (by
  constructor
  · change Nat.Prime 65809;norm_num
  · decide +kernel) no65809a0
theorem viaConic65809 : PowerfulEuclid.Cube.Primitive.SquareGoal 65809:=squareGoal (by decide +kernel) (clearNorm 65809 65809 (by norm_num) (by decide) (by decide) [shape65809o0] (by decide +kernel))
private def curve65921a0 : Chart := ⟨65921,15146719,7552600,126115481,59319,490710958460,-25553060,-12019,40,-3977042775323,-213,21177752778595,322225,20,10⟩
private def box65921a0 := curve65921a0.asBox
private theorem pass65921a0 : window curve65921a0 box65921a0 qs29 0 11=true := by decide +kernel
private theorem no65921a0 {u v:ℤ} : ¬ Parameters curve65921a0 u v := by
  apply misses (b:=box65921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass65921a0
private def shape65921o0 : Shape 65921:=primeShape curve65921a0 (by
  constructor
  · change Nat.Prime 65921;norm_num
  · decide +kernel) no65921a0
theorem viaConic65921 : PowerfulEuclid.Cube.Primitive.SquareGoal 65921:=squareGoal (by decide +kernel) (clearNorm 65921 65921 (by norm_num) (by decide) (by decide) [shape65921o0] (by decide +kernel))
private def shape65969o0 : Shape 65969:=badShape 65969 41 3843772 16502015 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape65969o1 : Shape 65969:=badShape 65969 41 10627828 13196225 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic65969 : PowerfulEuclid.Cube.Primitive.SquareGoal 65969:=squareGoal (by decide +kernel) (clearNorm 65969 41 (by norm_num) (by decide) (by decide) [shape65969o0,shape65969o1] (by decide +kernel))
private def curve66113a0 : Chart := ⟨66113,16998784,128671,52257380656285875316011614445234881135,51732072031987282972248674294095318208,15260771664284520082581009137445704268992,15158474892059583881849755593391368318,15006096845322280685651559850610458127,-21714109368065831,-96122794148540517834039550695638487830795916040544611792,16285031321011134,72089657781415221445776714838632168662497458123120683017,321523,72,61⟩
private def box66113a0 := curve66113a0.asBox
private theorem pass66113a0 : window curve66113a0 box66113a0 qs29 0 62=true := by decide +kernel
private theorem no66113a0 {u v:ℤ} : ¬ Parameters curve66113a0 u v := by
  apply misses (b:=box66113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤61 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass66113a0
private def curve66113a1 : Chart := ⟨66113,16998784,128671,518583988032219410994980925659497692095866320047145023,513371008757600600636965633179905778724258792988266560,151442567290618957382077618306691749664907963585571508624,-100290320692607122483731699426527456249640105432093108,-99282168926874330734480326637324728405655509169316673,-941265528534449155898853,27567668269770309392192893079615835600854569118901986667515788677883696186749110,3340595056150060917932692,-97838934434332820371281274322238475149518069977908866023447631798624693903631557,321523,88,49⟩
private def box66113a1 := curve66113a1.asBox
private theorem pass66113a1 : window curve66113a1 box66113a1 qs29 0 50=true := by decide +kernel
private theorem no66113a1 {u v:ℤ} : ¬ Parameters curve66113a1 u v := by
  apply misses (b:=box66113a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤49 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass66113a1
private def shape66113o0 : Shape 66113:=doubleShape curve66113a0 curve66113a1 17 3889 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no66113a0 no66113a1
private def curve66113a2 : Chart := ⟨66113,16925249,1584664,61498798820755637333243864032807323323933,48891922375695518765513113775323916311784,118427401726219945636456410806355211877758301,-3440352423526517746784651210822146172625,-2735101284276233518471083609189394296403,-257307044459919036,1704669446771970893531958694658168553884732542953880937918915,3704266956220633691,-24540916538878296245799995143051422828123591585649076862666924,321523,36,16⟩
private def box66113a2 := curve66113a2.asBox
private theorem pass66113a2 : window curve66113a2 box66113a2 qs29 0 17=true := by decide +kernel
private theorem no66113a2 {u v:ℤ} : ¬ Parameters curve66113a2 u v := by
  apply misses (b:=box66113a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass66113a2
private def curve66113a3 : Chart := ⟨66113,16925249,1584664,58740909273104603378170908734527016550471110756108253,46699382851902092701333963858754922339464277970098224,113116574502145426190697742145116284772302870283443450749,-12486058177259286939835230307120456464000125434908245,-9926492768778627073939185197890707979210425611434043,-322148270168781802658670,7745808182840435605567369057087821571456165678359337366898595980782845148809019,4233835223542359474392359,-101799322101374624226922711099801657066182761876726744922667756075157194191116146,321523,41,14⟩
private def box66113a3 := curve66113a3.asBox
private theorem pass66113a3 : window curve66113a3 box66113a3 qs29 0 15=true := by decide +kernel
private theorem no66113a3 {u v:ℤ} : ¬ Parameters curve66113a3 u v := by
  apply misses (b:=box66113a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass66113a3
private def shape66113o1 : Shape 66113:=doubleShape curve66113a2 curve66113a3 17 3889 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no66113a2 no66113a3
theorem viaConic66113 : PowerfulEuclid.Cube.Primitive.SquareGoal 66113:=squareGoal (by decide +kernel) (clearNorm 66113 17 (by norm_num) (by decide) (by decide) [shape66113o0,shape66113o1] (by decide +kernel))
private def curve66161a0 : Chart := ⟨66161,16297216,4899575,67623628135,12459064928,252469002973816,7050900048,1299066967,743,19558834381278608,-8378,-220543626441927561,321348,36,6⟩
private def box66161a0 := curve66161a0.asBox
private theorem pass66161a0 : window curve66161a0 box66161a0 qs29 0 7=true := by decide +kernel
private theorem no66161a0 {u v:ℤ} : ¬ Parameters curve66161a0 u v := by
  apply misses (b:=box66161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass66161a0
private def shape66161o0 : Shape 66161:=primeShape curve66161a0 (by
  constructor
  · change Nat.Prime 66161;norm_num
  · decide +kernel) no66161a0
theorem viaConic66161 : PowerfulEuclid.Cube.Primitive.SquareGoal 66161:=squareGoal (by decide +kernel) (clearNorm 66161 66161 (by norm_num) (by decide) (by decide) [shape66161o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,5,3,11,19,3,5,0,3,101,0,3,13,7,3,257,5,3,157,0,3,5,0,3,37,11,3,7,59,3,151,5]
private def accepted : List ℕ:=[65809,65921,65969,66113,66161]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4113+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4113 {b : ℕ} (lo : 65809≤b) (hi : b<66321) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4113,by omega⟩
  have eq : 16*(4113+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic65809
  · exact viaConic65921
  · exact viaConic65969
  · exact viaConic66113
  · exact viaConic66161
#print axioms conicRange4113
end PrimeQuartic191889.AllSmall
