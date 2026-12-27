import EntryBoxes
import BandPoleSeries

/-!
# Entry boxes at the 049 band modes 86..205: AI e j and the mode-pole entry hb046 e j
-/

namespace CRALP.EntryBoxes

open CRALP.GridTrace CRALP.DirectedInterval CRALP.DirectedEvaluation CRALP.ResolventEnclosure
  CRALP.FrequencyBoxes CRALP.PrimeBoxes CRALP.PoleBoxes CRALP.DigammaBoxes CRALP.PoleConst
  CRALP.PoleSeries

set_option maxRecDepth 200000
set_option maxHeartbeats 0

noncomputable def rsB086 : Grid := gdiv d086.im (twoV 86)
def thB086 : Grid := thBox CRALP.BulkTrig.J086N2.Sin.out CRALP.BulkTrig.J086N3.Sin.out CRALP.BulkTrig.J086N4.Sin.out CRALP.BulkTrig.J086N5.Sin.out CRALP.BulkTrig.J086N7.Sin.out CRALP.BulkTrig.J086N8.Sin.out CRALP.BulkTrig.J086N9.Sin.out
noncomputable def aiB086 : Grid := aiBox false 86 rsB086 thB086
theorem ai086 : Encl aiB086 (CRALP.GammaEntries.AI false 86) := ai_box false rs086 th086
theorem hb086 : Encl (hbBox false 86 (cmBox false 86) (pmpBox false 86 CRALP.BulkTrig.J086N2.Cos.out CRALP.BulkTrig.J086N3.Cos.out CRALP.BulkTrig.J086N4.Cos.out CRALP.BulkTrig.J086N5.Cos.out CRALP.BulkTrig.J086N7.Cos.out CRALP.BulkTrig.J086N8.Cos.out CRALP.BulkTrig.J086N9.Cos.out CRALP.BulkTrig.J086N2.Sin.out CRALP.BulkTrig.J086N3.Sin.out CRALP.BulkTrig.J086N4.Sin.out CRALP.BulkTrig.J086N5.Sin.out CRALP.BulkTrig.J086N7.Sin.out CRALP.BulkTrig.J086N8.Sin.out CRALP.BulkTrig.J086N9.Sin.out) lamBox086
    (esB false 86 (gdiv d086.im (twoV 86)) lamBox086)) (CRALP.NativeFormAttachment.hb046 false 86) :=
  hb_box false cmF086 pmpF086 lam086 esF086 (by decide +kernel)
noncomputable def rsB087 : Grid := gdiv d087.im (twoV 87)
def thB087 : Grid := thBox CRALP.BulkTrig.J087N2.Sin.out CRALP.BulkTrig.J087N3.Sin.out CRALP.BulkTrig.J087N4.Sin.out CRALP.BulkTrig.J087N5.Sin.out CRALP.BulkTrig.J087N7.Sin.out CRALP.BulkTrig.J087N8.Sin.out CRALP.BulkTrig.J087N9.Sin.out
noncomputable def aiB087 : Grid := aiBox true 87 rsB087 thB087
theorem ai087 : Encl aiB087 (CRALP.GammaEntries.AI true 87) := ai_box true rs087 th087
theorem hb087 : Encl (hbBox true 87 (cmBox true 87) (pmpBox true 87 CRALP.BulkTrig.J087N2.Cos.out CRALP.BulkTrig.J087N3.Cos.out CRALP.BulkTrig.J087N4.Cos.out CRALP.BulkTrig.J087N5.Cos.out CRALP.BulkTrig.J087N7.Cos.out CRALP.BulkTrig.J087N8.Cos.out CRALP.BulkTrig.J087N9.Cos.out CRALP.BulkTrig.J087N2.Sin.out CRALP.BulkTrig.J087N3.Sin.out CRALP.BulkTrig.J087N4.Sin.out CRALP.BulkTrig.J087N5.Sin.out CRALP.BulkTrig.J087N7.Sin.out CRALP.BulkTrig.J087N8.Sin.out CRALP.BulkTrig.J087N9.Sin.out) lamBox087
    (esB true 87 (gdiv d087.im (twoV 87)) lamBox087)) (CRALP.NativeFormAttachment.hb046 true 87) :=
  hb_box true cmT087 pmpT087 lam087 esT087 (by decide +kernel)
noncomputable def rsB088 : Grid := gdiv d088.im (twoV 88)
def thB088 : Grid := thBox CRALP.BulkTrig.J088N2.Sin.out CRALP.BulkTrig.J088N3.Sin.out CRALP.BulkTrig.J088N4.Sin.out CRALP.BulkTrig.J088N5.Sin.out CRALP.BulkTrig.J088N7.Sin.out CRALP.BulkTrig.J088N8.Sin.out CRALP.BulkTrig.J088N9.Sin.out
noncomputable def aiB088 : Grid := aiBox false 88 rsB088 thB088
theorem ai088 : Encl aiB088 (CRALP.GammaEntries.AI false 88) := ai_box false rs088 th088
theorem hb088 : Encl (hbBox false 88 (cmBox false 88) (pmpBox false 88 CRALP.BulkTrig.J088N2.Cos.out CRALP.BulkTrig.J088N3.Cos.out CRALP.BulkTrig.J088N4.Cos.out CRALP.BulkTrig.J088N5.Cos.out CRALP.BulkTrig.J088N7.Cos.out CRALP.BulkTrig.J088N8.Cos.out CRALP.BulkTrig.J088N9.Cos.out CRALP.BulkTrig.J088N2.Sin.out CRALP.BulkTrig.J088N3.Sin.out CRALP.BulkTrig.J088N4.Sin.out CRALP.BulkTrig.J088N5.Sin.out CRALP.BulkTrig.J088N7.Sin.out CRALP.BulkTrig.J088N8.Sin.out CRALP.BulkTrig.J088N9.Sin.out) lamBox088
    (esB false 88 (gdiv d088.im (twoV 88)) lamBox088)) (CRALP.NativeFormAttachment.hb046 false 88) :=
  hb_box false cmF088 pmpF088 lam088 esF088 (by decide +kernel)
noncomputable def rsB089 : Grid := gdiv d089.im (twoV 89)
def thB089 : Grid := thBox CRALP.BulkTrig.J089N2.Sin.out CRALP.BulkTrig.J089N3.Sin.out CRALP.BulkTrig.J089N4.Sin.out CRALP.BulkTrig.J089N5.Sin.out CRALP.BulkTrig.J089N7.Sin.out CRALP.BulkTrig.J089N8.Sin.out CRALP.BulkTrig.J089N9.Sin.out
noncomputable def aiB089 : Grid := aiBox true 89 rsB089 thB089
theorem ai089 : Encl aiB089 (CRALP.GammaEntries.AI true 89) := ai_box true rs089 th089
theorem hb089 : Encl (hbBox true 89 (cmBox true 89) (pmpBox true 89 CRALP.BulkTrig.J089N2.Cos.out CRALP.BulkTrig.J089N3.Cos.out CRALP.BulkTrig.J089N4.Cos.out CRALP.BulkTrig.J089N5.Cos.out CRALP.BulkTrig.J089N7.Cos.out CRALP.BulkTrig.J089N8.Cos.out CRALP.BulkTrig.J089N9.Cos.out CRALP.BulkTrig.J089N2.Sin.out CRALP.BulkTrig.J089N3.Sin.out CRALP.BulkTrig.J089N4.Sin.out CRALP.BulkTrig.J089N5.Sin.out CRALP.BulkTrig.J089N7.Sin.out CRALP.BulkTrig.J089N8.Sin.out CRALP.BulkTrig.J089N9.Sin.out) lamBox089
    (esB true 89 (gdiv d089.im (twoV 89)) lamBox089)) (CRALP.NativeFormAttachment.hb046 true 89) :=
  hb_box true cmT089 pmpT089 lam089 esT089 (by decide +kernel)
noncomputable def rsB090 : Grid := gdiv d090.im (twoV 90)
def thB090 : Grid := thBox CRALP.BulkTrig.J090N2.Sin.out CRALP.BulkTrig.J090N3.Sin.out CRALP.BulkTrig.J090N4.Sin.out CRALP.BulkTrig.J090N5.Sin.out CRALP.BulkTrig.J090N7.Sin.out CRALP.BulkTrig.J090N8.Sin.out CRALP.BulkTrig.J090N9.Sin.out
noncomputable def aiB090 : Grid := aiBox false 90 rsB090 thB090
theorem ai090 : Encl aiB090 (CRALP.GammaEntries.AI false 90) := ai_box false rs090 th090
theorem hb090 : Encl (hbBox false 90 (cmBox false 90) (pmpBox false 90 CRALP.BulkTrig.J090N2.Cos.out CRALP.BulkTrig.J090N3.Cos.out CRALP.BulkTrig.J090N4.Cos.out CRALP.BulkTrig.J090N5.Cos.out CRALP.BulkTrig.J090N7.Cos.out CRALP.BulkTrig.J090N8.Cos.out CRALP.BulkTrig.J090N9.Cos.out CRALP.BulkTrig.J090N2.Sin.out CRALP.BulkTrig.J090N3.Sin.out CRALP.BulkTrig.J090N4.Sin.out CRALP.BulkTrig.J090N5.Sin.out CRALP.BulkTrig.J090N7.Sin.out CRALP.BulkTrig.J090N8.Sin.out CRALP.BulkTrig.J090N9.Sin.out) lamBox090
    (esB false 90 (gdiv d090.im (twoV 90)) lamBox090)) (CRALP.NativeFormAttachment.hb046 false 90) :=
  hb_box false cmF090 pmpF090 lam090 esF090 (by decide +kernel)
noncomputable def rsB091 : Grid := gdiv d091.im (twoV 91)
def thB091 : Grid := thBox CRALP.BulkTrig.J091N2.Sin.out CRALP.BulkTrig.J091N3.Sin.out CRALP.BulkTrig.J091N4.Sin.out CRALP.BulkTrig.J091N5.Sin.out CRALP.BulkTrig.J091N7.Sin.out CRALP.BulkTrig.J091N8.Sin.out CRALP.BulkTrig.J091N9.Sin.out
noncomputable def aiB091 : Grid := aiBox true 91 rsB091 thB091
theorem ai091 : Encl aiB091 (CRALP.GammaEntries.AI true 91) := ai_box true rs091 th091
theorem hb091 : Encl (hbBox true 91 (cmBox true 91) (pmpBox true 91 CRALP.BulkTrig.J091N2.Cos.out CRALP.BulkTrig.J091N3.Cos.out CRALP.BulkTrig.J091N4.Cos.out CRALP.BulkTrig.J091N5.Cos.out CRALP.BulkTrig.J091N7.Cos.out CRALP.BulkTrig.J091N8.Cos.out CRALP.BulkTrig.J091N9.Cos.out CRALP.BulkTrig.J091N2.Sin.out CRALP.BulkTrig.J091N3.Sin.out CRALP.BulkTrig.J091N4.Sin.out CRALP.BulkTrig.J091N5.Sin.out CRALP.BulkTrig.J091N7.Sin.out CRALP.BulkTrig.J091N8.Sin.out CRALP.BulkTrig.J091N9.Sin.out) lamBox091
    (esB true 91 (gdiv d091.im (twoV 91)) lamBox091)) (CRALP.NativeFormAttachment.hb046 true 91) :=
  hb_box true cmT091 pmpT091 lam091 esT091 (by decide +kernel)
noncomputable def rsB092 : Grid := gdiv d092.im (twoV 92)
def thB092 : Grid := thBox CRALP.BulkTrig.J092N2.Sin.out CRALP.BulkTrig.J092N3.Sin.out CRALP.BulkTrig.J092N4.Sin.out CRALP.BulkTrig.J092N5.Sin.out CRALP.BulkTrig.J092N7.Sin.out CRALP.BulkTrig.J092N8.Sin.out CRALP.BulkTrig.J092N9.Sin.out
noncomputable def aiB092 : Grid := aiBox false 92 rsB092 thB092
theorem ai092 : Encl aiB092 (CRALP.GammaEntries.AI false 92) := ai_box false rs092 th092
theorem hb092 : Encl (hbBox false 92 (cmBox false 92) (pmpBox false 92 CRALP.BulkTrig.J092N2.Cos.out CRALP.BulkTrig.J092N3.Cos.out CRALP.BulkTrig.J092N4.Cos.out CRALP.BulkTrig.J092N5.Cos.out CRALP.BulkTrig.J092N7.Cos.out CRALP.BulkTrig.J092N8.Cos.out CRALP.BulkTrig.J092N9.Cos.out CRALP.BulkTrig.J092N2.Sin.out CRALP.BulkTrig.J092N3.Sin.out CRALP.BulkTrig.J092N4.Sin.out CRALP.BulkTrig.J092N5.Sin.out CRALP.BulkTrig.J092N7.Sin.out CRALP.BulkTrig.J092N8.Sin.out CRALP.BulkTrig.J092N9.Sin.out) lamBox092
    (esB false 92 (gdiv d092.im (twoV 92)) lamBox092)) (CRALP.NativeFormAttachment.hb046 false 92) :=
  hb_box false cmF092 pmpF092 lam092 esF092 (by decide +kernel)
noncomputable def rsB093 : Grid := gdiv d093.im (twoV 93)
def thB093 : Grid := thBox CRALP.BulkTrig.J093N2.Sin.out CRALP.BulkTrig.J093N3.Sin.out CRALP.BulkTrig.J093N4.Sin.out CRALP.BulkTrig.J093N5.Sin.out CRALP.BulkTrig.J093N7.Sin.out CRALP.BulkTrig.J093N8.Sin.out CRALP.BulkTrig.J093N9.Sin.out
noncomputable def aiB093 : Grid := aiBox true 93 rsB093 thB093
theorem ai093 : Encl aiB093 (CRALP.GammaEntries.AI true 93) := ai_box true rs093 th093
theorem hb093 : Encl (hbBox true 93 (cmBox true 93) (pmpBox true 93 CRALP.BulkTrig.J093N2.Cos.out CRALP.BulkTrig.J093N3.Cos.out CRALP.BulkTrig.J093N4.Cos.out CRALP.BulkTrig.J093N5.Cos.out CRALP.BulkTrig.J093N7.Cos.out CRALP.BulkTrig.J093N8.Cos.out CRALP.BulkTrig.J093N9.Cos.out CRALP.BulkTrig.J093N2.Sin.out CRALP.BulkTrig.J093N3.Sin.out CRALP.BulkTrig.J093N4.Sin.out CRALP.BulkTrig.J093N5.Sin.out CRALP.BulkTrig.J093N7.Sin.out CRALP.BulkTrig.J093N8.Sin.out CRALP.BulkTrig.J093N9.Sin.out) lamBox093
    (esB true 93 (gdiv d093.im (twoV 93)) lamBox093)) (CRALP.NativeFormAttachment.hb046 true 93) :=
  hb_box true cmT093 pmpT093 lam093 esT093 (by decide +kernel)
noncomputable def rsB094 : Grid := gdiv d094.im (twoV 94)
def thB094 : Grid := thBox CRALP.BulkTrig.J094N2.Sin.out CRALP.BulkTrig.J094N3.Sin.out CRALP.BulkTrig.J094N4.Sin.out CRALP.BulkTrig.J094N5.Sin.out CRALP.BulkTrig.J094N7.Sin.out CRALP.BulkTrig.J094N8.Sin.out CRALP.BulkTrig.J094N9.Sin.out
noncomputable def aiB094 : Grid := aiBox false 94 rsB094 thB094
theorem ai094 : Encl aiB094 (CRALP.GammaEntries.AI false 94) := ai_box false rs094 th094
theorem hb094 : Encl (hbBox false 94 (cmBox false 94) (pmpBox false 94 CRALP.BulkTrig.J094N2.Cos.out CRALP.BulkTrig.J094N3.Cos.out CRALP.BulkTrig.J094N4.Cos.out CRALP.BulkTrig.J094N5.Cos.out CRALP.BulkTrig.J094N7.Cos.out CRALP.BulkTrig.J094N8.Cos.out CRALP.BulkTrig.J094N9.Cos.out CRALP.BulkTrig.J094N2.Sin.out CRALP.BulkTrig.J094N3.Sin.out CRALP.BulkTrig.J094N4.Sin.out CRALP.BulkTrig.J094N5.Sin.out CRALP.BulkTrig.J094N7.Sin.out CRALP.BulkTrig.J094N8.Sin.out CRALP.BulkTrig.J094N9.Sin.out) lamBox094
    (esB false 94 (gdiv d094.im (twoV 94)) lamBox094)) (CRALP.NativeFormAttachment.hb046 false 94) :=
  hb_box false cmF094 pmpF094 lam094 esF094 (by decide +kernel)
noncomputable def rsB095 : Grid := gdiv d095.im (twoV 95)
def thB095 : Grid := thBox CRALP.BulkTrig.J095N2.Sin.out CRALP.BulkTrig.J095N3.Sin.out CRALP.BulkTrig.J095N4.Sin.out CRALP.BulkTrig.J095N5.Sin.out CRALP.BulkTrig.J095N7.Sin.out CRALP.BulkTrig.J095N8.Sin.out CRALP.BulkTrig.J095N9.Sin.out
noncomputable def aiB095 : Grid := aiBox true 95 rsB095 thB095
theorem ai095 : Encl aiB095 (CRALP.GammaEntries.AI true 95) := ai_box true rs095 th095
theorem hb095 : Encl (hbBox true 95 (cmBox true 95) (pmpBox true 95 CRALP.BulkTrig.J095N2.Cos.out CRALP.BulkTrig.J095N3.Cos.out CRALP.BulkTrig.J095N4.Cos.out CRALP.BulkTrig.J095N5.Cos.out CRALP.BulkTrig.J095N7.Cos.out CRALP.BulkTrig.J095N8.Cos.out CRALP.BulkTrig.J095N9.Cos.out CRALP.BulkTrig.J095N2.Sin.out CRALP.BulkTrig.J095N3.Sin.out CRALP.BulkTrig.J095N4.Sin.out CRALP.BulkTrig.J095N5.Sin.out CRALP.BulkTrig.J095N7.Sin.out CRALP.BulkTrig.J095N8.Sin.out CRALP.BulkTrig.J095N9.Sin.out) lamBox095
    (esB true 95 (gdiv d095.im (twoV 95)) lamBox095)) (CRALP.NativeFormAttachment.hb046 true 95) :=
  hb_box true cmT095 pmpT095 lam095 esT095 (by decide +kernel)
noncomputable def rsB096 : Grid := gdiv d096.im (twoV 96)
def thB096 : Grid := thBox CRALP.BulkTrig.J096N2.Sin.out CRALP.BulkTrig.J096N3.Sin.out CRALP.BulkTrig.J096N4.Sin.out CRALP.BulkTrig.J096N5.Sin.out CRALP.BulkTrig.J096N7.Sin.out CRALP.BulkTrig.J096N8.Sin.out CRALP.BulkTrig.J096N9.Sin.out
noncomputable def aiB096 : Grid := aiBox false 96 rsB096 thB096
theorem ai096 : Encl aiB096 (CRALP.GammaEntries.AI false 96) := ai_box false rs096 th096
theorem hb096 : Encl (hbBox false 96 (cmBox false 96) (pmpBox false 96 CRALP.BulkTrig.J096N2.Cos.out CRALP.BulkTrig.J096N3.Cos.out CRALP.BulkTrig.J096N4.Cos.out CRALP.BulkTrig.J096N5.Cos.out CRALP.BulkTrig.J096N7.Cos.out CRALP.BulkTrig.J096N8.Cos.out CRALP.BulkTrig.J096N9.Cos.out CRALP.BulkTrig.J096N2.Sin.out CRALP.BulkTrig.J096N3.Sin.out CRALP.BulkTrig.J096N4.Sin.out CRALP.BulkTrig.J096N5.Sin.out CRALP.BulkTrig.J096N7.Sin.out CRALP.BulkTrig.J096N8.Sin.out CRALP.BulkTrig.J096N9.Sin.out) lamBox096
    (esB false 96 (gdiv d096.im (twoV 96)) lamBox096)) (CRALP.NativeFormAttachment.hb046 false 96) :=
  hb_box false cmF096 pmpF096 lam096 esF096 (by decide +kernel)
noncomputable def rsB097 : Grid := gdiv d097.im (twoV 97)
def thB097 : Grid := thBox CRALP.BulkTrig.J097N2.Sin.out CRALP.BulkTrig.J097N3.Sin.out CRALP.BulkTrig.J097N4.Sin.out CRALP.BulkTrig.J097N5.Sin.out CRALP.BulkTrig.J097N7.Sin.out CRALP.BulkTrig.J097N8.Sin.out CRALP.BulkTrig.J097N9.Sin.out
noncomputable def aiB097 : Grid := aiBox true 97 rsB097 thB097
theorem ai097 : Encl aiB097 (CRALP.GammaEntries.AI true 97) := ai_box true rs097 th097
theorem hb097 : Encl (hbBox true 97 (cmBox true 97) (pmpBox true 97 CRALP.BulkTrig.J097N2.Cos.out CRALP.BulkTrig.J097N3.Cos.out CRALP.BulkTrig.J097N4.Cos.out CRALP.BulkTrig.J097N5.Cos.out CRALP.BulkTrig.J097N7.Cos.out CRALP.BulkTrig.J097N8.Cos.out CRALP.BulkTrig.J097N9.Cos.out CRALP.BulkTrig.J097N2.Sin.out CRALP.BulkTrig.J097N3.Sin.out CRALP.BulkTrig.J097N4.Sin.out CRALP.BulkTrig.J097N5.Sin.out CRALP.BulkTrig.J097N7.Sin.out CRALP.BulkTrig.J097N8.Sin.out CRALP.BulkTrig.J097N9.Sin.out) lamBox097
    (esB true 97 (gdiv d097.im (twoV 97)) lamBox097)) (CRALP.NativeFormAttachment.hb046 true 97) :=
  hb_box true cmT097 pmpT097 lam097 esT097 (by decide +kernel)
noncomputable def rsB098 : Grid := gdiv d098.im (twoV 98)
def thB098 : Grid := thBox CRALP.BulkTrig.J098N2.Sin.out CRALP.BulkTrig.J098N3.Sin.out CRALP.BulkTrig.J098N4.Sin.out CRALP.BulkTrig.J098N5.Sin.out CRALP.BulkTrig.J098N7.Sin.out CRALP.BulkTrig.J098N8.Sin.out CRALP.BulkTrig.J098N9.Sin.out
noncomputable def aiB098 : Grid := aiBox false 98 rsB098 thB098
theorem ai098 : Encl aiB098 (CRALP.GammaEntries.AI false 98) := ai_box false rs098 th098
theorem hb098 : Encl (hbBox false 98 (cmBox false 98) (pmpBox false 98 CRALP.BulkTrig.J098N2.Cos.out CRALP.BulkTrig.J098N3.Cos.out CRALP.BulkTrig.J098N4.Cos.out CRALP.BulkTrig.J098N5.Cos.out CRALP.BulkTrig.J098N7.Cos.out CRALP.BulkTrig.J098N8.Cos.out CRALP.BulkTrig.J098N9.Cos.out CRALP.BulkTrig.J098N2.Sin.out CRALP.BulkTrig.J098N3.Sin.out CRALP.BulkTrig.J098N4.Sin.out CRALP.BulkTrig.J098N5.Sin.out CRALP.BulkTrig.J098N7.Sin.out CRALP.BulkTrig.J098N8.Sin.out CRALP.BulkTrig.J098N9.Sin.out) lamBox098
    (esB false 98 (gdiv d098.im (twoV 98)) lamBox098)) (CRALP.NativeFormAttachment.hb046 false 98) :=
  hb_box false cmF098 pmpF098 lam098 esF098 (by decide +kernel)
noncomputable def rsB099 : Grid := gdiv d099.im (twoV 99)
def thB099 : Grid := thBox CRALP.BulkTrig.J099N2.Sin.out CRALP.BulkTrig.J099N3.Sin.out CRALP.BulkTrig.J099N4.Sin.out CRALP.BulkTrig.J099N5.Sin.out CRALP.BulkTrig.J099N7.Sin.out CRALP.BulkTrig.J099N8.Sin.out CRALP.BulkTrig.J099N9.Sin.out
noncomputable def aiB099 : Grid := aiBox true 99 rsB099 thB099
theorem ai099 : Encl aiB099 (CRALP.GammaEntries.AI true 99) := ai_box true rs099 th099
theorem hb099 : Encl (hbBox true 99 (cmBox true 99) (pmpBox true 99 CRALP.BulkTrig.J099N2.Cos.out CRALP.BulkTrig.J099N3.Cos.out CRALP.BulkTrig.J099N4.Cos.out CRALP.BulkTrig.J099N5.Cos.out CRALP.BulkTrig.J099N7.Cos.out CRALP.BulkTrig.J099N8.Cos.out CRALP.BulkTrig.J099N9.Cos.out CRALP.BulkTrig.J099N2.Sin.out CRALP.BulkTrig.J099N3.Sin.out CRALP.BulkTrig.J099N4.Sin.out CRALP.BulkTrig.J099N5.Sin.out CRALP.BulkTrig.J099N7.Sin.out CRALP.BulkTrig.J099N8.Sin.out CRALP.BulkTrig.J099N9.Sin.out) lamBox099
    (esB true 99 (gdiv d099.im (twoV 99)) lamBox099)) (CRALP.NativeFormAttachment.hb046 true 99) :=
  hb_box true cmT099 pmpT099 lam099 esT099 (by decide +kernel)
noncomputable def rsB100 : Grid := gdiv d100.im (twoV 100)
def thB100 : Grid := thBox CRALP.BulkTrig.J100N2.Sin.out CRALP.BulkTrig.J100N3.Sin.out CRALP.BulkTrig.J100N4.Sin.out CRALP.BulkTrig.J100N5.Sin.out CRALP.BulkTrig.J100N7.Sin.out CRALP.BulkTrig.J100N8.Sin.out CRALP.BulkTrig.J100N9.Sin.out
noncomputable def aiB100 : Grid := aiBox false 100 rsB100 thB100
theorem ai100 : Encl aiB100 (CRALP.GammaEntries.AI false 100) := ai_box false rs100 th100
theorem hb100 : Encl (hbBox false 100 (cmBox false 100) (pmpBox false 100 CRALP.BulkTrig.J100N2.Cos.out CRALP.BulkTrig.J100N3.Cos.out CRALP.BulkTrig.J100N4.Cos.out CRALP.BulkTrig.J100N5.Cos.out CRALP.BulkTrig.J100N7.Cos.out CRALP.BulkTrig.J100N8.Cos.out CRALP.BulkTrig.J100N9.Cos.out CRALP.BulkTrig.J100N2.Sin.out CRALP.BulkTrig.J100N3.Sin.out CRALP.BulkTrig.J100N4.Sin.out CRALP.BulkTrig.J100N5.Sin.out CRALP.BulkTrig.J100N7.Sin.out CRALP.BulkTrig.J100N8.Sin.out CRALP.BulkTrig.J100N9.Sin.out) lamBox100
    (esB false 100 (gdiv d100.im (twoV 100)) lamBox100)) (CRALP.NativeFormAttachment.hb046 false 100) :=
  hb_box false cmF100 pmpF100 lam100 esF100 (by decide +kernel)
noncomputable def rsB101 : Grid := gdiv d101.im (twoV 101)
def thB101 : Grid := thBox CRALP.BulkTrig.J101N2.Sin.out CRALP.BulkTrig.J101N3.Sin.out CRALP.BulkTrig.J101N4.Sin.out CRALP.BulkTrig.J101N5.Sin.out CRALP.BulkTrig.J101N7.Sin.out CRALP.BulkTrig.J101N8.Sin.out CRALP.BulkTrig.J101N9.Sin.out
noncomputable def aiB101 : Grid := aiBox true 101 rsB101 thB101
theorem ai101 : Encl aiB101 (CRALP.GammaEntries.AI true 101) := ai_box true rs101 th101
theorem hb101 : Encl (hbBox true 101 (cmBox true 101) (pmpBox true 101 CRALP.BulkTrig.J101N2.Cos.out CRALP.BulkTrig.J101N3.Cos.out CRALP.BulkTrig.J101N4.Cos.out CRALP.BulkTrig.J101N5.Cos.out CRALP.BulkTrig.J101N7.Cos.out CRALP.BulkTrig.J101N8.Cos.out CRALP.BulkTrig.J101N9.Cos.out CRALP.BulkTrig.J101N2.Sin.out CRALP.BulkTrig.J101N3.Sin.out CRALP.BulkTrig.J101N4.Sin.out CRALP.BulkTrig.J101N5.Sin.out CRALP.BulkTrig.J101N7.Sin.out CRALP.BulkTrig.J101N8.Sin.out CRALP.BulkTrig.J101N9.Sin.out) lamBox101
    (esB true 101 (gdiv d101.im (twoV 101)) lamBox101)) (CRALP.NativeFormAttachment.hb046 true 101) :=
  hb_box true cmT101 pmpT101 lam101 esT101 (by decide +kernel)
noncomputable def rsB102 : Grid := gdiv d102.im (twoV 102)
def thB102 : Grid := thBox CRALP.BulkTrig.J102N2.Sin.out CRALP.BulkTrig.J102N3.Sin.out CRALP.BulkTrig.J102N4.Sin.out CRALP.BulkTrig.J102N5.Sin.out CRALP.BulkTrig.J102N7.Sin.out CRALP.BulkTrig.J102N8.Sin.out CRALP.BulkTrig.J102N9.Sin.out
noncomputable def aiB102 : Grid := aiBox false 102 rsB102 thB102
theorem ai102 : Encl aiB102 (CRALP.GammaEntries.AI false 102) := ai_box false rs102 th102
theorem hb102 : Encl (hbBox false 102 (cmBox false 102) (pmpBox false 102 CRALP.BulkTrig.J102N2.Cos.out CRALP.BulkTrig.J102N3.Cos.out CRALP.BulkTrig.J102N4.Cos.out CRALP.BulkTrig.J102N5.Cos.out CRALP.BulkTrig.J102N7.Cos.out CRALP.BulkTrig.J102N8.Cos.out CRALP.BulkTrig.J102N9.Cos.out CRALP.BulkTrig.J102N2.Sin.out CRALP.BulkTrig.J102N3.Sin.out CRALP.BulkTrig.J102N4.Sin.out CRALP.BulkTrig.J102N5.Sin.out CRALP.BulkTrig.J102N7.Sin.out CRALP.BulkTrig.J102N8.Sin.out CRALP.BulkTrig.J102N9.Sin.out) lamBox102
    (esB false 102 (gdiv d102.im (twoV 102)) lamBox102)) (CRALP.NativeFormAttachment.hb046 false 102) :=
  hb_box false cmF102 pmpF102 lam102 esF102 (by decide +kernel)
noncomputable def rsB103 : Grid := gdiv d103.im (twoV 103)
def thB103 : Grid := thBox CRALP.BulkTrig.J103N2.Sin.out CRALP.BulkTrig.J103N3.Sin.out CRALP.BulkTrig.J103N4.Sin.out CRALP.BulkTrig.J103N5.Sin.out CRALP.BulkTrig.J103N7.Sin.out CRALP.BulkTrig.J103N8.Sin.out CRALP.BulkTrig.J103N9.Sin.out
noncomputable def aiB103 : Grid := aiBox true 103 rsB103 thB103
theorem ai103 : Encl aiB103 (CRALP.GammaEntries.AI true 103) := ai_box true rs103 th103
theorem hb103 : Encl (hbBox true 103 (cmBox true 103) (pmpBox true 103 CRALP.BulkTrig.J103N2.Cos.out CRALP.BulkTrig.J103N3.Cos.out CRALP.BulkTrig.J103N4.Cos.out CRALP.BulkTrig.J103N5.Cos.out CRALP.BulkTrig.J103N7.Cos.out CRALP.BulkTrig.J103N8.Cos.out CRALP.BulkTrig.J103N9.Cos.out CRALP.BulkTrig.J103N2.Sin.out CRALP.BulkTrig.J103N3.Sin.out CRALP.BulkTrig.J103N4.Sin.out CRALP.BulkTrig.J103N5.Sin.out CRALP.BulkTrig.J103N7.Sin.out CRALP.BulkTrig.J103N8.Sin.out CRALP.BulkTrig.J103N9.Sin.out) lamBox103
    (esB true 103 (gdiv d103.im (twoV 103)) lamBox103)) (CRALP.NativeFormAttachment.hb046 true 103) :=
  hb_box true cmT103 pmpT103 lam103 esT103 (by decide +kernel)
noncomputable def rsB104 : Grid := gdiv d104.im (twoV 104)
def thB104 : Grid := thBox CRALP.BulkTrig.J104N2.Sin.out CRALP.BulkTrig.J104N3.Sin.out CRALP.BulkTrig.J104N4.Sin.out CRALP.BulkTrig.J104N5.Sin.out CRALP.BulkTrig.J104N7.Sin.out CRALP.BulkTrig.J104N8.Sin.out CRALP.BulkTrig.J104N9.Sin.out
noncomputable def aiB104 : Grid := aiBox false 104 rsB104 thB104
theorem ai104 : Encl aiB104 (CRALP.GammaEntries.AI false 104) := ai_box false rs104 th104
theorem hb104 : Encl (hbBox false 104 (cmBox false 104) (pmpBox false 104 CRALP.BulkTrig.J104N2.Cos.out CRALP.BulkTrig.J104N3.Cos.out CRALP.BulkTrig.J104N4.Cos.out CRALP.BulkTrig.J104N5.Cos.out CRALP.BulkTrig.J104N7.Cos.out CRALP.BulkTrig.J104N8.Cos.out CRALP.BulkTrig.J104N9.Cos.out CRALP.BulkTrig.J104N2.Sin.out CRALP.BulkTrig.J104N3.Sin.out CRALP.BulkTrig.J104N4.Sin.out CRALP.BulkTrig.J104N5.Sin.out CRALP.BulkTrig.J104N7.Sin.out CRALP.BulkTrig.J104N8.Sin.out CRALP.BulkTrig.J104N9.Sin.out) lamBox104
    (esB false 104 (gdiv d104.im (twoV 104)) lamBox104)) (CRALP.NativeFormAttachment.hb046 false 104) :=
  hb_box false cmF104 pmpF104 lam104 esF104 (by decide +kernel)
noncomputable def rsB105 : Grid := gdiv d105.im (twoV 105)
def thB105 : Grid := thBox CRALP.BulkTrig.J105N2.Sin.out CRALP.BulkTrig.J105N3.Sin.out CRALP.BulkTrig.J105N4.Sin.out CRALP.BulkTrig.J105N5.Sin.out CRALP.BulkTrig.J105N7.Sin.out CRALP.BulkTrig.J105N8.Sin.out CRALP.BulkTrig.J105N9.Sin.out
noncomputable def aiB105 : Grid := aiBox true 105 rsB105 thB105
theorem ai105 : Encl aiB105 (CRALP.GammaEntries.AI true 105) := ai_box true rs105 th105
theorem hb105 : Encl (hbBox true 105 (cmBox true 105) (pmpBox true 105 CRALP.BulkTrig.J105N2.Cos.out CRALP.BulkTrig.J105N3.Cos.out CRALP.BulkTrig.J105N4.Cos.out CRALP.BulkTrig.J105N5.Cos.out CRALP.BulkTrig.J105N7.Cos.out CRALP.BulkTrig.J105N8.Cos.out CRALP.BulkTrig.J105N9.Cos.out CRALP.BulkTrig.J105N2.Sin.out CRALP.BulkTrig.J105N3.Sin.out CRALP.BulkTrig.J105N4.Sin.out CRALP.BulkTrig.J105N5.Sin.out CRALP.BulkTrig.J105N7.Sin.out CRALP.BulkTrig.J105N8.Sin.out CRALP.BulkTrig.J105N9.Sin.out) lamBox105
    (esB true 105 (gdiv d105.im (twoV 105)) lamBox105)) (CRALP.NativeFormAttachment.hb046 true 105) :=
  hb_box true cmT105 pmpT105 lam105 esT105 (by decide +kernel)
noncomputable def rsB106 : Grid := gdiv d106.im (twoV 106)
def thB106 : Grid := thBox CRALP.BulkTrig.J106N2.Sin.out CRALP.BulkTrig.J106N3.Sin.out CRALP.BulkTrig.J106N4.Sin.out CRALP.BulkTrig.J106N5.Sin.out CRALP.BulkTrig.J106N7.Sin.out CRALP.BulkTrig.J106N8.Sin.out CRALP.BulkTrig.J106N9.Sin.out
noncomputable def aiB106 : Grid := aiBox false 106 rsB106 thB106
theorem ai106 : Encl aiB106 (CRALP.GammaEntries.AI false 106) := ai_box false rs106 th106
theorem hb106 : Encl (hbBox false 106 (cmBox false 106) (pmpBox false 106 CRALP.BulkTrig.J106N2.Cos.out CRALP.BulkTrig.J106N3.Cos.out CRALP.BulkTrig.J106N4.Cos.out CRALP.BulkTrig.J106N5.Cos.out CRALP.BulkTrig.J106N7.Cos.out CRALP.BulkTrig.J106N8.Cos.out CRALP.BulkTrig.J106N9.Cos.out CRALP.BulkTrig.J106N2.Sin.out CRALP.BulkTrig.J106N3.Sin.out CRALP.BulkTrig.J106N4.Sin.out CRALP.BulkTrig.J106N5.Sin.out CRALP.BulkTrig.J106N7.Sin.out CRALP.BulkTrig.J106N8.Sin.out CRALP.BulkTrig.J106N9.Sin.out) lamBox106
    (esB false 106 (gdiv d106.im (twoV 106)) lamBox106)) (CRALP.NativeFormAttachment.hb046 false 106) :=
  hb_box false cmF106 pmpF106 lam106 esF106 (by decide +kernel)
noncomputable def rsB107 : Grid := gdiv d107.im (twoV 107)
def thB107 : Grid := thBox CRALP.BulkTrig.J107N2.Sin.out CRALP.BulkTrig.J107N3.Sin.out CRALP.BulkTrig.J107N4.Sin.out CRALP.BulkTrig.J107N5.Sin.out CRALP.BulkTrig.J107N7.Sin.out CRALP.BulkTrig.J107N8.Sin.out CRALP.BulkTrig.J107N9.Sin.out
noncomputable def aiB107 : Grid := aiBox true 107 rsB107 thB107
theorem ai107 : Encl aiB107 (CRALP.GammaEntries.AI true 107) := ai_box true rs107 th107
theorem hb107 : Encl (hbBox true 107 (cmBox true 107) (pmpBox true 107 CRALP.BulkTrig.J107N2.Cos.out CRALP.BulkTrig.J107N3.Cos.out CRALP.BulkTrig.J107N4.Cos.out CRALP.BulkTrig.J107N5.Cos.out CRALP.BulkTrig.J107N7.Cos.out CRALP.BulkTrig.J107N8.Cos.out CRALP.BulkTrig.J107N9.Cos.out CRALP.BulkTrig.J107N2.Sin.out CRALP.BulkTrig.J107N3.Sin.out CRALP.BulkTrig.J107N4.Sin.out CRALP.BulkTrig.J107N5.Sin.out CRALP.BulkTrig.J107N7.Sin.out CRALP.BulkTrig.J107N8.Sin.out CRALP.BulkTrig.J107N9.Sin.out) lamBox107
    (esB true 107 (gdiv d107.im (twoV 107)) lamBox107)) (CRALP.NativeFormAttachment.hb046 true 107) :=
  hb_box true cmT107 pmpT107 lam107 esT107 (by decide +kernel)
noncomputable def rsB108 : Grid := gdiv d108.im (twoV 108)
def thB108 : Grid := thBox CRALP.BulkTrig.J108N2.Sin.out CRALP.BulkTrig.J108N3.Sin.out CRALP.BulkTrig.J108N4.Sin.out CRALP.BulkTrig.J108N5.Sin.out CRALP.BulkTrig.J108N7.Sin.out CRALP.BulkTrig.J108N8.Sin.out CRALP.BulkTrig.J108N9.Sin.out
noncomputable def aiB108 : Grid := aiBox false 108 rsB108 thB108
theorem ai108 : Encl aiB108 (CRALP.GammaEntries.AI false 108) := ai_box false rs108 th108
theorem hb108 : Encl (hbBox false 108 (cmBox false 108) (pmpBox false 108 CRALP.BulkTrig.J108N2.Cos.out CRALP.BulkTrig.J108N3.Cos.out CRALP.BulkTrig.J108N4.Cos.out CRALP.BulkTrig.J108N5.Cos.out CRALP.BulkTrig.J108N7.Cos.out CRALP.BulkTrig.J108N8.Cos.out CRALP.BulkTrig.J108N9.Cos.out CRALP.BulkTrig.J108N2.Sin.out CRALP.BulkTrig.J108N3.Sin.out CRALP.BulkTrig.J108N4.Sin.out CRALP.BulkTrig.J108N5.Sin.out CRALP.BulkTrig.J108N7.Sin.out CRALP.BulkTrig.J108N8.Sin.out CRALP.BulkTrig.J108N9.Sin.out) lamBox108
    (esB false 108 (gdiv d108.im (twoV 108)) lamBox108)) (CRALP.NativeFormAttachment.hb046 false 108) :=
  hb_box false cmF108 pmpF108 lam108 esF108 (by decide +kernel)
noncomputable def rsB109 : Grid := gdiv d109.im (twoV 109)
def thB109 : Grid := thBox CRALP.BulkTrig.J109N2.Sin.out CRALP.BulkTrig.J109N3.Sin.out CRALP.BulkTrig.J109N4.Sin.out CRALP.BulkTrig.J109N5.Sin.out CRALP.BulkTrig.J109N7.Sin.out CRALP.BulkTrig.J109N8.Sin.out CRALP.BulkTrig.J109N9.Sin.out
noncomputable def aiB109 : Grid := aiBox true 109 rsB109 thB109
theorem ai109 : Encl aiB109 (CRALP.GammaEntries.AI true 109) := ai_box true rs109 th109
theorem hb109 : Encl (hbBox true 109 (cmBox true 109) (pmpBox true 109 CRALP.BulkTrig.J109N2.Cos.out CRALP.BulkTrig.J109N3.Cos.out CRALP.BulkTrig.J109N4.Cos.out CRALP.BulkTrig.J109N5.Cos.out CRALP.BulkTrig.J109N7.Cos.out CRALP.BulkTrig.J109N8.Cos.out CRALP.BulkTrig.J109N9.Cos.out CRALP.BulkTrig.J109N2.Sin.out CRALP.BulkTrig.J109N3.Sin.out CRALP.BulkTrig.J109N4.Sin.out CRALP.BulkTrig.J109N5.Sin.out CRALP.BulkTrig.J109N7.Sin.out CRALP.BulkTrig.J109N8.Sin.out CRALP.BulkTrig.J109N9.Sin.out) lamBox109
    (esB true 109 (gdiv d109.im (twoV 109)) lamBox109)) (CRALP.NativeFormAttachment.hb046 true 109) :=
  hb_box true cmT109 pmpT109 lam109 esT109 (by decide +kernel)
noncomputable def rsB110 : Grid := gdiv d110.im (twoV 110)
def thB110 : Grid := thBox CRALP.BulkTrig.J110N2.Sin.out CRALP.BulkTrig.J110N3.Sin.out CRALP.BulkTrig.J110N4.Sin.out CRALP.BulkTrig.J110N5.Sin.out CRALP.BulkTrig.J110N7.Sin.out CRALP.BulkTrig.J110N8.Sin.out CRALP.BulkTrig.J110N9.Sin.out
noncomputable def aiB110 : Grid := aiBox false 110 rsB110 thB110
theorem ai110 : Encl aiB110 (CRALP.GammaEntries.AI false 110) := ai_box false rs110 th110
theorem hb110 : Encl (hbBox false 110 (cmBox false 110) (pmpBox false 110 CRALP.BulkTrig.J110N2.Cos.out CRALP.BulkTrig.J110N3.Cos.out CRALP.BulkTrig.J110N4.Cos.out CRALP.BulkTrig.J110N5.Cos.out CRALP.BulkTrig.J110N7.Cos.out CRALP.BulkTrig.J110N8.Cos.out CRALP.BulkTrig.J110N9.Cos.out CRALP.BulkTrig.J110N2.Sin.out CRALP.BulkTrig.J110N3.Sin.out CRALP.BulkTrig.J110N4.Sin.out CRALP.BulkTrig.J110N5.Sin.out CRALP.BulkTrig.J110N7.Sin.out CRALP.BulkTrig.J110N8.Sin.out CRALP.BulkTrig.J110N9.Sin.out) lamBox110
    (esB false 110 (gdiv d110.im (twoV 110)) lamBox110)) (CRALP.NativeFormAttachment.hb046 false 110) :=
  hb_box false cmF110 pmpF110 lam110 esF110 (by decide +kernel)
noncomputable def rsB111 : Grid := gdiv d111.im (twoV 111)
def thB111 : Grid := thBox CRALP.BulkTrig.J111N2.Sin.out CRALP.BulkTrig.J111N3.Sin.out CRALP.BulkTrig.J111N4.Sin.out CRALP.BulkTrig.J111N5.Sin.out CRALP.BulkTrig.J111N7.Sin.out CRALP.BulkTrig.J111N8.Sin.out CRALP.BulkTrig.J111N9.Sin.out
noncomputable def aiB111 : Grid := aiBox true 111 rsB111 thB111
theorem ai111 : Encl aiB111 (CRALP.GammaEntries.AI true 111) := ai_box true rs111 th111
theorem hb111 : Encl (hbBox true 111 (cmBox true 111) (pmpBox true 111 CRALP.BulkTrig.J111N2.Cos.out CRALP.BulkTrig.J111N3.Cos.out CRALP.BulkTrig.J111N4.Cos.out CRALP.BulkTrig.J111N5.Cos.out CRALP.BulkTrig.J111N7.Cos.out CRALP.BulkTrig.J111N8.Cos.out CRALP.BulkTrig.J111N9.Cos.out CRALP.BulkTrig.J111N2.Sin.out CRALP.BulkTrig.J111N3.Sin.out CRALP.BulkTrig.J111N4.Sin.out CRALP.BulkTrig.J111N5.Sin.out CRALP.BulkTrig.J111N7.Sin.out CRALP.BulkTrig.J111N8.Sin.out CRALP.BulkTrig.J111N9.Sin.out) lamBox111
    (esB true 111 (gdiv d111.im (twoV 111)) lamBox111)) (CRALP.NativeFormAttachment.hb046 true 111) :=
  hb_box true cmT111 pmpT111 lam111 esT111 (by decide +kernel)
noncomputable def rsB112 : Grid := gdiv d112.im (twoV 112)
def thB112 : Grid := thBox CRALP.BulkTrig.J112N2.Sin.out CRALP.BulkTrig.J112N3.Sin.out CRALP.BulkTrig.J112N4.Sin.out CRALP.BulkTrig.J112N5.Sin.out CRALP.BulkTrig.J112N7.Sin.out CRALP.BulkTrig.J112N8.Sin.out CRALP.BulkTrig.J112N9.Sin.out
noncomputable def aiB112 : Grid := aiBox false 112 rsB112 thB112
theorem ai112 : Encl aiB112 (CRALP.GammaEntries.AI false 112) := ai_box false rs112 th112
theorem hb112 : Encl (hbBox false 112 (cmBox false 112) (pmpBox false 112 CRALP.BulkTrig.J112N2.Cos.out CRALP.BulkTrig.J112N3.Cos.out CRALP.BulkTrig.J112N4.Cos.out CRALP.BulkTrig.J112N5.Cos.out CRALP.BulkTrig.J112N7.Cos.out CRALP.BulkTrig.J112N8.Cos.out CRALP.BulkTrig.J112N9.Cos.out CRALP.BulkTrig.J112N2.Sin.out CRALP.BulkTrig.J112N3.Sin.out CRALP.BulkTrig.J112N4.Sin.out CRALP.BulkTrig.J112N5.Sin.out CRALP.BulkTrig.J112N7.Sin.out CRALP.BulkTrig.J112N8.Sin.out CRALP.BulkTrig.J112N9.Sin.out) lamBox112
    (esB false 112 (gdiv d112.im (twoV 112)) lamBox112)) (CRALP.NativeFormAttachment.hb046 false 112) :=
  hb_box false cmF112 pmpF112 lam112 esF112 (by decide +kernel)
noncomputable def rsB113 : Grid := gdiv d113.im (twoV 113)
def thB113 : Grid := thBox CRALP.BulkTrig.J113N2.Sin.out CRALP.BulkTrig.J113N3.Sin.out CRALP.BulkTrig.J113N4.Sin.out CRALP.BulkTrig.J113N5.Sin.out CRALP.BulkTrig.J113N7.Sin.out CRALP.BulkTrig.J113N8.Sin.out CRALP.BulkTrig.J113N9.Sin.out
noncomputable def aiB113 : Grid := aiBox true 113 rsB113 thB113
theorem ai113 : Encl aiB113 (CRALP.GammaEntries.AI true 113) := ai_box true rs113 th113
theorem hb113 : Encl (hbBox true 113 (cmBox true 113) (pmpBox true 113 CRALP.BulkTrig.J113N2.Cos.out CRALP.BulkTrig.J113N3.Cos.out CRALP.BulkTrig.J113N4.Cos.out CRALP.BulkTrig.J113N5.Cos.out CRALP.BulkTrig.J113N7.Cos.out CRALP.BulkTrig.J113N8.Cos.out CRALP.BulkTrig.J113N9.Cos.out CRALP.BulkTrig.J113N2.Sin.out CRALP.BulkTrig.J113N3.Sin.out CRALP.BulkTrig.J113N4.Sin.out CRALP.BulkTrig.J113N5.Sin.out CRALP.BulkTrig.J113N7.Sin.out CRALP.BulkTrig.J113N8.Sin.out CRALP.BulkTrig.J113N9.Sin.out) lamBox113
    (esB true 113 (gdiv d113.im (twoV 113)) lamBox113)) (CRALP.NativeFormAttachment.hb046 true 113) :=
  hb_box true cmT113 pmpT113 lam113 esT113 (by decide +kernel)
noncomputable def rsB114 : Grid := gdiv d114.im (twoV 114)
def thB114 : Grid := thBox CRALP.BulkTrig.J114N2.Sin.out CRALP.BulkTrig.J114N3.Sin.out CRALP.BulkTrig.J114N4.Sin.out CRALP.BulkTrig.J114N5.Sin.out CRALP.BulkTrig.J114N7.Sin.out CRALP.BulkTrig.J114N8.Sin.out CRALP.BulkTrig.J114N9.Sin.out
noncomputable def aiB114 : Grid := aiBox false 114 rsB114 thB114
theorem ai114 : Encl aiB114 (CRALP.GammaEntries.AI false 114) := ai_box false rs114 th114
theorem hb114 : Encl (hbBox false 114 (cmBox false 114) (pmpBox false 114 CRALP.BulkTrig.J114N2.Cos.out CRALP.BulkTrig.J114N3.Cos.out CRALP.BulkTrig.J114N4.Cos.out CRALP.BulkTrig.J114N5.Cos.out CRALP.BulkTrig.J114N7.Cos.out CRALP.BulkTrig.J114N8.Cos.out CRALP.BulkTrig.J114N9.Cos.out CRALP.BulkTrig.J114N2.Sin.out CRALP.BulkTrig.J114N3.Sin.out CRALP.BulkTrig.J114N4.Sin.out CRALP.BulkTrig.J114N5.Sin.out CRALP.BulkTrig.J114N7.Sin.out CRALP.BulkTrig.J114N8.Sin.out CRALP.BulkTrig.J114N9.Sin.out) lamBox114
    (esB false 114 (gdiv d114.im (twoV 114)) lamBox114)) (CRALP.NativeFormAttachment.hb046 false 114) :=
  hb_box false cmF114 pmpF114 lam114 esF114 (by decide +kernel)
noncomputable def rsB115 : Grid := gdiv d115.im (twoV 115)
def thB115 : Grid := thBox CRALP.BulkTrig.J115N2.Sin.out CRALP.BulkTrig.J115N3.Sin.out CRALP.BulkTrig.J115N4.Sin.out CRALP.BulkTrig.J115N5.Sin.out CRALP.BulkTrig.J115N7.Sin.out CRALP.BulkTrig.J115N8.Sin.out CRALP.BulkTrig.J115N9.Sin.out
noncomputable def aiB115 : Grid := aiBox true 115 rsB115 thB115
theorem ai115 : Encl aiB115 (CRALP.GammaEntries.AI true 115) := ai_box true rs115 th115
theorem hb115 : Encl (hbBox true 115 (cmBox true 115) (pmpBox true 115 CRALP.BulkTrig.J115N2.Cos.out CRALP.BulkTrig.J115N3.Cos.out CRALP.BulkTrig.J115N4.Cos.out CRALP.BulkTrig.J115N5.Cos.out CRALP.BulkTrig.J115N7.Cos.out CRALP.BulkTrig.J115N8.Cos.out CRALP.BulkTrig.J115N9.Cos.out CRALP.BulkTrig.J115N2.Sin.out CRALP.BulkTrig.J115N3.Sin.out CRALP.BulkTrig.J115N4.Sin.out CRALP.BulkTrig.J115N5.Sin.out CRALP.BulkTrig.J115N7.Sin.out CRALP.BulkTrig.J115N8.Sin.out CRALP.BulkTrig.J115N9.Sin.out) lamBox115
    (esB true 115 (gdiv d115.im (twoV 115)) lamBox115)) (CRALP.NativeFormAttachment.hb046 true 115) :=
  hb_box true cmT115 pmpT115 lam115 esT115 (by decide +kernel)
noncomputable def rsB116 : Grid := gdiv d116.im (twoV 116)
def thB116 : Grid := thBox CRALP.BulkTrig.J116N2.Sin.out CRALP.BulkTrig.J116N3.Sin.out CRALP.BulkTrig.J116N4.Sin.out CRALP.BulkTrig.J116N5.Sin.out CRALP.BulkTrig.J116N7.Sin.out CRALP.BulkTrig.J116N8.Sin.out CRALP.BulkTrig.J116N9.Sin.out
noncomputable def aiB116 : Grid := aiBox false 116 rsB116 thB116
theorem ai116 : Encl aiB116 (CRALP.GammaEntries.AI false 116) := ai_box false rs116 th116
theorem hb116 : Encl (hbBox false 116 (cmBox false 116) (pmpBox false 116 CRALP.BulkTrig.J116N2.Cos.out CRALP.BulkTrig.J116N3.Cos.out CRALP.BulkTrig.J116N4.Cos.out CRALP.BulkTrig.J116N5.Cos.out CRALP.BulkTrig.J116N7.Cos.out CRALP.BulkTrig.J116N8.Cos.out CRALP.BulkTrig.J116N9.Cos.out CRALP.BulkTrig.J116N2.Sin.out CRALP.BulkTrig.J116N3.Sin.out CRALP.BulkTrig.J116N4.Sin.out CRALP.BulkTrig.J116N5.Sin.out CRALP.BulkTrig.J116N7.Sin.out CRALP.BulkTrig.J116N8.Sin.out CRALP.BulkTrig.J116N9.Sin.out) lamBox116
    (esB false 116 (gdiv d116.im (twoV 116)) lamBox116)) (CRALP.NativeFormAttachment.hb046 false 116) :=
  hb_box false cmF116 pmpF116 lam116 esF116 (by decide +kernel)
noncomputable def rsB117 : Grid := gdiv d117.im (twoV 117)
def thB117 : Grid := thBox CRALP.BulkTrig.J117N2.Sin.out CRALP.BulkTrig.J117N3.Sin.out CRALP.BulkTrig.J117N4.Sin.out CRALP.BulkTrig.J117N5.Sin.out CRALP.BulkTrig.J117N7.Sin.out CRALP.BulkTrig.J117N8.Sin.out CRALP.BulkTrig.J117N9.Sin.out
noncomputable def aiB117 : Grid := aiBox true 117 rsB117 thB117
theorem ai117 : Encl aiB117 (CRALP.GammaEntries.AI true 117) := ai_box true rs117 th117
theorem hb117 : Encl (hbBox true 117 (cmBox true 117) (pmpBox true 117 CRALP.BulkTrig.J117N2.Cos.out CRALP.BulkTrig.J117N3.Cos.out CRALP.BulkTrig.J117N4.Cos.out CRALP.BulkTrig.J117N5.Cos.out CRALP.BulkTrig.J117N7.Cos.out CRALP.BulkTrig.J117N8.Cos.out CRALP.BulkTrig.J117N9.Cos.out CRALP.BulkTrig.J117N2.Sin.out CRALP.BulkTrig.J117N3.Sin.out CRALP.BulkTrig.J117N4.Sin.out CRALP.BulkTrig.J117N5.Sin.out CRALP.BulkTrig.J117N7.Sin.out CRALP.BulkTrig.J117N8.Sin.out CRALP.BulkTrig.J117N9.Sin.out) lamBox117
    (esB true 117 (gdiv d117.im (twoV 117)) lamBox117)) (CRALP.NativeFormAttachment.hb046 true 117) :=
  hb_box true cmT117 pmpT117 lam117 esT117 (by decide +kernel)
noncomputable def rsB118 : Grid := gdiv d118.im (twoV 118)
def thB118 : Grid := thBox CRALP.BulkTrig.J118N2.Sin.out CRALP.BulkTrig.J118N3.Sin.out CRALP.BulkTrig.J118N4.Sin.out CRALP.BulkTrig.J118N5.Sin.out CRALP.BulkTrig.J118N7.Sin.out CRALP.BulkTrig.J118N8.Sin.out CRALP.BulkTrig.J118N9.Sin.out
noncomputable def aiB118 : Grid := aiBox false 118 rsB118 thB118
theorem ai118 : Encl aiB118 (CRALP.GammaEntries.AI false 118) := ai_box false rs118 th118
theorem hb118 : Encl (hbBox false 118 (cmBox false 118) (pmpBox false 118 CRALP.BulkTrig.J118N2.Cos.out CRALP.BulkTrig.J118N3.Cos.out CRALP.BulkTrig.J118N4.Cos.out CRALP.BulkTrig.J118N5.Cos.out CRALP.BulkTrig.J118N7.Cos.out CRALP.BulkTrig.J118N8.Cos.out CRALP.BulkTrig.J118N9.Cos.out CRALP.BulkTrig.J118N2.Sin.out CRALP.BulkTrig.J118N3.Sin.out CRALP.BulkTrig.J118N4.Sin.out CRALP.BulkTrig.J118N5.Sin.out CRALP.BulkTrig.J118N7.Sin.out CRALP.BulkTrig.J118N8.Sin.out CRALP.BulkTrig.J118N9.Sin.out) lamBox118
    (esB false 118 (gdiv d118.im (twoV 118)) lamBox118)) (CRALP.NativeFormAttachment.hb046 false 118) :=
  hb_box false cmF118 pmpF118 lam118 esF118 (by decide +kernel)
noncomputable def rsB119 : Grid := gdiv d119.im (twoV 119)
def thB119 : Grid := thBox CRALP.BulkTrig.J119N2.Sin.out CRALP.BulkTrig.J119N3.Sin.out CRALP.BulkTrig.J119N4.Sin.out CRALP.BulkTrig.J119N5.Sin.out CRALP.BulkTrig.J119N7.Sin.out CRALP.BulkTrig.J119N8.Sin.out CRALP.BulkTrig.J119N9.Sin.out
noncomputable def aiB119 : Grid := aiBox true 119 rsB119 thB119
theorem ai119 : Encl aiB119 (CRALP.GammaEntries.AI true 119) := ai_box true rs119 th119
theorem hb119 : Encl (hbBox true 119 (cmBox true 119) (pmpBox true 119 CRALP.BulkTrig.J119N2.Cos.out CRALP.BulkTrig.J119N3.Cos.out CRALP.BulkTrig.J119N4.Cos.out CRALP.BulkTrig.J119N5.Cos.out CRALP.BulkTrig.J119N7.Cos.out CRALP.BulkTrig.J119N8.Cos.out CRALP.BulkTrig.J119N9.Cos.out CRALP.BulkTrig.J119N2.Sin.out CRALP.BulkTrig.J119N3.Sin.out CRALP.BulkTrig.J119N4.Sin.out CRALP.BulkTrig.J119N5.Sin.out CRALP.BulkTrig.J119N7.Sin.out CRALP.BulkTrig.J119N8.Sin.out CRALP.BulkTrig.J119N9.Sin.out) lamBox119
    (esB true 119 (gdiv d119.im (twoV 119)) lamBox119)) (CRALP.NativeFormAttachment.hb046 true 119) :=
  hb_box true cmT119 pmpT119 lam119 esT119 (by decide +kernel)
noncomputable def rsB120 : Grid := gdiv d120.im (twoV 120)
def thB120 : Grid := thBox CRALP.BulkTrig.J120N2.Sin.out CRALP.BulkTrig.J120N3.Sin.out CRALP.BulkTrig.J120N4.Sin.out CRALP.BulkTrig.J120N5.Sin.out CRALP.BulkTrig.J120N7.Sin.out CRALP.BulkTrig.J120N8.Sin.out CRALP.BulkTrig.J120N9.Sin.out
noncomputable def aiB120 : Grid := aiBox false 120 rsB120 thB120
theorem ai120 : Encl aiB120 (CRALP.GammaEntries.AI false 120) := ai_box false rs120 th120
theorem hb120 : Encl (hbBox false 120 (cmBox false 120) (pmpBox false 120 CRALP.BulkTrig.J120N2.Cos.out CRALP.BulkTrig.J120N3.Cos.out CRALP.BulkTrig.J120N4.Cos.out CRALP.BulkTrig.J120N5.Cos.out CRALP.BulkTrig.J120N7.Cos.out CRALP.BulkTrig.J120N8.Cos.out CRALP.BulkTrig.J120N9.Cos.out CRALP.BulkTrig.J120N2.Sin.out CRALP.BulkTrig.J120N3.Sin.out CRALP.BulkTrig.J120N4.Sin.out CRALP.BulkTrig.J120N5.Sin.out CRALP.BulkTrig.J120N7.Sin.out CRALP.BulkTrig.J120N8.Sin.out CRALP.BulkTrig.J120N9.Sin.out) lamBox120
    (esB false 120 (gdiv d120.im (twoV 120)) lamBox120)) (CRALP.NativeFormAttachment.hb046 false 120) :=
  hb_box false cmF120 pmpF120 lam120 esF120 (by decide +kernel)
noncomputable def rsB121 : Grid := gdiv d121.im (twoV 121)
def thB121 : Grid := thBox CRALP.BulkTrig.J121N2.Sin.out CRALP.BulkTrig.J121N3.Sin.out CRALP.BulkTrig.J121N4.Sin.out CRALP.BulkTrig.J121N5.Sin.out CRALP.BulkTrig.J121N7.Sin.out CRALP.BulkTrig.J121N8.Sin.out CRALP.BulkTrig.J121N9.Sin.out
noncomputable def aiB121 : Grid := aiBox true 121 rsB121 thB121
theorem ai121 : Encl aiB121 (CRALP.GammaEntries.AI true 121) := ai_box true rs121 th121
theorem hb121 : Encl (hbBox true 121 (cmBox true 121) (pmpBox true 121 CRALP.BulkTrig.J121N2.Cos.out CRALP.BulkTrig.J121N3.Cos.out CRALP.BulkTrig.J121N4.Cos.out CRALP.BulkTrig.J121N5.Cos.out CRALP.BulkTrig.J121N7.Cos.out CRALP.BulkTrig.J121N8.Cos.out CRALP.BulkTrig.J121N9.Cos.out CRALP.BulkTrig.J121N2.Sin.out CRALP.BulkTrig.J121N3.Sin.out CRALP.BulkTrig.J121N4.Sin.out CRALP.BulkTrig.J121N5.Sin.out CRALP.BulkTrig.J121N7.Sin.out CRALP.BulkTrig.J121N8.Sin.out CRALP.BulkTrig.J121N9.Sin.out) lamBox121
    (esB true 121 (gdiv d121.im (twoV 121)) lamBox121)) (CRALP.NativeFormAttachment.hb046 true 121) :=
  hb_box true cmT121 pmpT121 lam121 esT121 (by decide +kernel)
noncomputable def rsB122 : Grid := gdiv d122.im (twoV 122)
def thB122 : Grid := thBox CRALP.BulkTrig.J122N2.Sin.out CRALP.BulkTrig.J122N3.Sin.out CRALP.BulkTrig.J122N4.Sin.out CRALP.BulkTrig.J122N5.Sin.out CRALP.BulkTrig.J122N7.Sin.out CRALP.BulkTrig.J122N8.Sin.out CRALP.BulkTrig.J122N9.Sin.out
noncomputable def aiB122 : Grid := aiBox false 122 rsB122 thB122
theorem ai122 : Encl aiB122 (CRALP.GammaEntries.AI false 122) := ai_box false rs122 th122
theorem hb122 : Encl (hbBox false 122 (cmBox false 122) (pmpBox false 122 CRALP.BulkTrig.J122N2.Cos.out CRALP.BulkTrig.J122N3.Cos.out CRALP.BulkTrig.J122N4.Cos.out CRALP.BulkTrig.J122N5.Cos.out CRALP.BulkTrig.J122N7.Cos.out CRALP.BulkTrig.J122N8.Cos.out CRALP.BulkTrig.J122N9.Cos.out CRALP.BulkTrig.J122N2.Sin.out CRALP.BulkTrig.J122N3.Sin.out CRALP.BulkTrig.J122N4.Sin.out CRALP.BulkTrig.J122N5.Sin.out CRALP.BulkTrig.J122N7.Sin.out CRALP.BulkTrig.J122N8.Sin.out CRALP.BulkTrig.J122N9.Sin.out) lamBox122
    (esB false 122 (gdiv d122.im (twoV 122)) lamBox122)) (CRALP.NativeFormAttachment.hb046 false 122) :=
  hb_box false cmF122 pmpF122 lam122 esF122 (by decide +kernel)
noncomputable def rsB123 : Grid := gdiv d123.im (twoV 123)
def thB123 : Grid := thBox CRALP.BulkTrig.J123N2.Sin.out CRALP.BulkTrig.J123N3.Sin.out CRALP.BulkTrig.J123N4.Sin.out CRALP.BulkTrig.J123N5.Sin.out CRALP.BulkTrig.J123N7.Sin.out CRALP.BulkTrig.J123N8.Sin.out CRALP.BulkTrig.J123N9.Sin.out
noncomputable def aiB123 : Grid := aiBox true 123 rsB123 thB123
theorem ai123 : Encl aiB123 (CRALP.GammaEntries.AI true 123) := ai_box true rs123 th123
theorem hb123 : Encl (hbBox true 123 (cmBox true 123) (pmpBox true 123 CRALP.BulkTrig.J123N2.Cos.out CRALP.BulkTrig.J123N3.Cos.out CRALP.BulkTrig.J123N4.Cos.out CRALP.BulkTrig.J123N5.Cos.out CRALP.BulkTrig.J123N7.Cos.out CRALP.BulkTrig.J123N8.Cos.out CRALP.BulkTrig.J123N9.Cos.out CRALP.BulkTrig.J123N2.Sin.out CRALP.BulkTrig.J123N3.Sin.out CRALP.BulkTrig.J123N4.Sin.out CRALP.BulkTrig.J123N5.Sin.out CRALP.BulkTrig.J123N7.Sin.out CRALP.BulkTrig.J123N8.Sin.out CRALP.BulkTrig.J123N9.Sin.out) lamBox123
    (esB true 123 (gdiv d123.im (twoV 123)) lamBox123)) (CRALP.NativeFormAttachment.hb046 true 123) :=
  hb_box true cmT123 pmpT123 lam123 esT123 (by decide +kernel)
noncomputable def rsB124 : Grid := gdiv d124.im (twoV 124)
def thB124 : Grid := thBox CRALP.BulkTrig.J124N2.Sin.out CRALP.BulkTrig.J124N3.Sin.out CRALP.BulkTrig.J124N4.Sin.out CRALP.BulkTrig.J124N5.Sin.out CRALP.BulkTrig.J124N7.Sin.out CRALP.BulkTrig.J124N8.Sin.out CRALP.BulkTrig.J124N9.Sin.out
noncomputable def aiB124 : Grid := aiBox false 124 rsB124 thB124
theorem ai124 : Encl aiB124 (CRALP.GammaEntries.AI false 124) := ai_box false rs124 th124
theorem hb124 : Encl (hbBox false 124 (cmBox false 124) (pmpBox false 124 CRALP.BulkTrig.J124N2.Cos.out CRALP.BulkTrig.J124N3.Cos.out CRALP.BulkTrig.J124N4.Cos.out CRALP.BulkTrig.J124N5.Cos.out CRALP.BulkTrig.J124N7.Cos.out CRALP.BulkTrig.J124N8.Cos.out CRALP.BulkTrig.J124N9.Cos.out CRALP.BulkTrig.J124N2.Sin.out CRALP.BulkTrig.J124N3.Sin.out CRALP.BulkTrig.J124N4.Sin.out CRALP.BulkTrig.J124N5.Sin.out CRALP.BulkTrig.J124N7.Sin.out CRALP.BulkTrig.J124N8.Sin.out CRALP.BulkTrig.J124N9.Sin.out) lamBox124
    (esB false 124 (gdiv d124.im (twoV 124)) lamBox124)) (CRALP.NativeFormAttachment.hb046 false 124) :=
  hb_box false cmF124 pmpF124 lam124 esF124 (by decide +kernel)
noncomputable def rsB125 : Grid := gdiv d125.im (twoV 125)
def thB125 : Grid := thBox CRALP.BulkTrig.J125N2.Sin.out CRALP.BulkTrig.J125N3.Sin.out CRALP.BulkTrig.J125N4.Sin.out CRALP.BulkTrig.J125N5.Sin.out CRALP.BulkTrig.J125N7.Sin.out CRALP.BulkTrig.J125N8.Sin.out CRALP.BulkTrig.J125N9.Sin.out
noncomputable def aiB125 : Grid := aiBox true 125 rsB125 thB125
theorem ai125 : Encl aiB125 (CRALP.GammaEntries.AI true 125) := ai_box true rs125 th125
theorem hb125 : Encl (hbBox true 125 (cmBox true 125) (pmpBox true 125 CRALP.BulkTrig.J125N2.Cos.out CRALP.BulkTrig.J125N3.Cos.out CRALP.BulkTrig.J125N4.Cos.out CRALP.BulkTrig.J125N5.Cos.out CRALP.BulkTrig.J125N7.Cos.out CRALP.BulkTrig.J125N8.Cos.out CRALP.BulkTrig.J125N9.Cos.out CRALP.BulkTrig.J125N2.Sin.out CRALP.BulkTrig.J125N3.Sin.out CRALP.BulkTrig.J125N4.Sin.out CRALP.BulkTrig.J125N5.Sin.out CRALP.BulkTrig.J125N7.Sin.out CRALP.BulkTrig.J125N8.Sin.out CRALP.BulkTrig.J125N9.Sin.out) lamBox125
    (esB true 125 (gdiv d125.im (twoV 125)) lamBox125)) (CRALP.NativeFormAttachment.hb046 true 125) :=
  hb_box true cmT125 pmpT125 lam125 esT125 (by decide +kernel)
noncomputable def rsB126 : Grid := gdiv d126.im (twoV 126)
def thB126 : Grid := thBox CRALP.BulkTrig.J126N2.Sin.out CRALP.BulkTrig.J126N3.Sin.out CRALP.BulkTrig.J126N4.Sin.out CRALP.BulkTrig.J126N5.Sin.out CRALP.BulkTrig.J126N7.Sin.out CRALP.BulkTrig.J126N8.Sin.out CRALP.BulkTrig.J126N9.Sin.out
noncomputable def aiB126 : Grid := aiBox false 126 rsB126 thB126
theorem ai126 : Encl aiB126 (CRALP.GammaEntries.AI false 126) := ai_box false rs126 th126
theorem hb126 : Encl (hbBox false 126 (cmBox false 126) (pmpBox false 126 CRALP.BulkTrig.J126N2.Cos.out CRALP.BulkTrig.J126N3.Cos.out CRALP.BulkTrig.J126N4.Cos.out CRALP.BulkTrig.J126N5.Cos.out CRALP.BulkTrig.J126N7.Cos.out CRALP.BulkTrig.J126N8.Cos.out CRALP.BulkTrig.J126N9.Cos.out CRALP.BulkTrig.J126N2.Sin.out CRALP.BulkTrig.J126N3.Sin.out CRALP.BulkTrig.J126N4.Sin.out CRALP.BulkTrig.J126N5.Sin.out CRALP.BulkTrig.J126N7.Sin.out CRALP.BulkTrig.J126N8.Sin.out CRALP.BulkTrig.J126N9.Sin.out) lamBox126
    (esB false 126 (gdiv d126.im (twoV 126)) lamBox126)) (CRALP.NativeFormAttachment.hb046 false 126) :=
  hb_box false cmF126 pmpF126 lam126 esF126 (by decide +kernel)
noncomputable def rsB127 : Grid := gdiv d127.im (twoV 127)
def thB127 : Grid := thBox CRALP.BulkTrig.J127N2.Sin.out CRALP.BulkTrig.J127N3.Sin.out CRALP.BulkTrig.J127N4.Sin.out CRALP.BulkTrig.J127N5.Sin.out CRALP.BulkTrig.J127N7.Sin.out CRALP.BulkTrig.J127N8.Sin.out CRALP.BulkTrig.J127N9.Sin.out
noncomputable def aiB127 : Grid := aiBox true 127 rsB127 thB127
theorem ai127 : Encl aiB127 (CRALP.GammaEntries.AI true 127) := ai_box true rs127 th127
theorem hb127 : Encl (hbBox true 127 (cmBox true 127) (pmpBox true 127 CRALP.BulkTrig.J127N2.Cos.out CRALP.BulkTrig.J127N3.Cos.out CRALP.BulkTrig.J127N4.Cos.out CRALP.BulkTrig.J127N5.Cos.out CRALP.BulkTrig.J127N7.Cos.out CRALP.BulkTrig.J127N8.Cos.out CRALP.BulkTrig.J127N9.Cos.out CRALP.BulkTrig.J127N2.Sin.out CRALP.BulkTrig.J127N3.Sin.out CRALP.BulkTrig.J127N4.Sin.out CRALP.BulkTrig.J127N5.Sin.out CRALP.BulkTrig.J127N7.Sin.out CRALP.BulkTrig.J127N8.Sin.out CRALP.BulkTrig.J127N9.Sin.out) lamBox127
    (esB true 127 (gdiv d127.im (twoV 127)) lamBox127)) (CRALP.NativeFormAttachment.hb046 true 127) :=
  hb_box true cmT127 pmpT127 lam127 esT127 (by decide +kernel)
noncomputable def rsB128 : Grid := gdiv d128.im (twoV 128)
def thB128 : Grid := thBox CRALP.BulkTrig.J128N2.Sin.out CRALP.BulkTrig.J128N3.Sin.out CRALP.BulkTrig.J128N4.Sin.out CRALP.BulkTrig.J128N5.Sin.out CRALP.BulkTrig.J128N7.Sin.out CRALP.BulkTrig.J128N8.Sin.out CRALP.BulkTrig.J128N9.Sin.out
noncomputable def aiB128 : Grid := aiBox false 128 rsB128 thB128
theorem ai128 : Encl aiB128 (CRALP.GammaEntries.AI false 128) := ai_box false rs128 th128
theorem hb128 : Encl (hbBox false 128 (cmBox false 128) (pmpBox false 128 CRALP.BulkTrig.J128N2.Cos.out CRALP.BulkTrig.J128N3.Cos.out CRALP.BulkTrig.J128N4.Cos.out CRALP.BulkTrig.J128N5.Cos.out CRALP.BulkTrig.J128N7.Cos.out CRALP.BulkTrig.J128N8.Cos.out CRALP.BulkTrig.J128N9.Cos.out CRALP.BulkTrig.J128N2.Sin.out CRALP.BulkTrig.J128N3.Sin.out CRALP.BulkTrig.J128N4.Sin.out CRALP.BulkTrig.J128N5.Sin.out CRALP.BulkTrig.J128N7.Sin.out CRALP.BulkTrig.J128N8.Sin.out CRALP.BulkTrig.J128N9.Sin.out) lamBox128
    (esB false 128 (gdiv d128.im (twoV 128)) lamBox128)) (CRALP.NativeFormAttachment.hb046 false 128) :=
  hb_box false cmF128 pmpF128 lam128 esF128 (by decide +kernel)
noncomputable def rsB129 : Grid := gdiv d129.im (twoV 129)
def thB129 : Grid := thBox CRALP.BulkTrig.J129N2.Sin.out CRALP.BulkTrig.J129N3.Sin.out CRALP.BulkTrig.J129N4.Sin.out CRALP.BulkTrig.J129N5.Sin.out CRALP.BulkTrig.J129N7.Sin.out CRALP.BulkTrig.J129N8.Sin.out CRALP.BulkTrig.J129N9.Sin.out
noncomputable def aiB129 : Grid := aiBox true 129 rsB129 thB129
theorem ai129 : Encl aiB129 (CRALP.GammaEntries.AI true 129) := ai_box true rs129 th129
theorem hb129 : Encl (hbBox true 129 (cmBox true 129) (pmpBox true 129 CRALP.BulkTrig.J129N2.Cos.out CRALP.BulkTrig.J129N3.Cos.out CRALP.BulkTrig.J129N4.Cos.out CRALP.BulkTrig.J129N5.Cos.out CRALP.BulkTrig.J129N7.Cos.out CRALP.BulkTrig.J129N8.Cos.out CRALP.BulkTrig.J129N9.Cos.out CRALP.BulkTrig.J129N2.Sin.out CRALP.BulkTrig.J129N3.Sin.out CRALP.BulkTrig.J129N4.Sin.out CRALP.BulkTrig.J129N5.Sin.out CRALP.BulkTrig.J129N7.Sin.out CRALP.BulkTrig.J129N8.Sin.out CRALP.BulkTrig.J129N9.Sin.out) lamBox129
    (esB true 129 (gdiv d129.im (twoV 129)) lamBox129)) (CRALP.NativeFormAttachment.hb046 true 129) :=
  hb_box true cmT129 pmpT129 lam129 esT129 (by decide +kernel)
noncomputable def rsB130 : Grid := gdiv d130.im (twoV 130)
def thB130 : Grid := thBox CRALP.BulkTrig.J130N2.Sin.out CRALP.BulkTrig.J130N3.Sin.out CRALP.BulkTrig.J130N4.Sin.out CRALP.BulkTrig.J130N5.Sin.out CRALP.BulkTrig.J130N7.Sin.out CRALP.BulkTrig.J130N8.Sin.out CRALP.BulkTrig.J130N9.Sin.out
noncomputable def aiB130 : Grid := aiBox false 130 rsB130 thB130
theorem ai130 : Encl aiB130 (CRALP.GammaEntries.AI false 130) := ai_box false rs130 th130
theorem hb130 : Encl (hbBox false 130 (cmBox false 130) (pmpBox false 130 CRALP.BulkTrig.J130N2.Cos.out CRALP.BulkTrig.J130N3.Cos.out CRALP.BulkTrig.J130N4.Cos.out CRALP.BulkTrig.J130N5.Cos.out CRALP.BulkTrig.J130N7.Cos.out CRALP.BulkTrig.J130N8.Cos.out CRALP.BulkTrig.J130N9.Cos.out CRALP.BulkTrig.J130N2.Sin.out CRALP.BulkTrig.J130N3.Sin.out CRALP.BulkTrig.J130N4.Sin.out CRALP.BulkTrig.J130N5.Sin.out CRALP.BulkTrig.J130N7.Sin.out CRALP.BulkTrig.J130N8.Sin.out CRALP.BulkTrig.J130N9.Sin.out) lamBox130
    (esB false 130 (gdiv d130.im (twoV 130)) lamBox130)) (CRALP.NativeFormAttachment.hb046 false 130) :=
  hb_box false cmF130 pmpF130 lam130 esF130 (by decide +kernel)
noncomputable def rsB131 : Grid := gdiv d131.im (twoV 131)
def thB131 : Grid := thBox CRALP.BulkTrig.J131N2.Sin.out CRALP.BulkTrig.J131N3.Sin.out CRALP.BulkTrig.J131N4.Sin.out CRALP.BulkTrig.J131N5.Sin.out CRALP.BulkTrig.J131N7.Sin.out CRALP.BulkTrig.J131N8.Sin.out CRALP.BulkTrig.J131N9.Sin.out
noncomputable def aiB131 : Grid := aiBox true 131 rsB131 thB131
theorem ai131 : Encl aiB131 (CRALP.GammaEntries.AI true 131) := ai_box true rs131 th131
theorem hb131 : Encl (hbBox true 131 (cmBox true 131) (pmpBox true 131 CRALP.BulkTrig.J131N2.Cos.out CRALP.BulkTrig.J131N3.Cos.out CRALP.BulkTrig.J131N4.Cos.out CRALP.BulkTrig.J131N5.Cos.out CRALP.BulkTrig.J131N7.Cos.out CRALP.BulkTrig.J131N8.Cos.out CRALP.BulkTrig.J131N9.Cos.out CRALP.BulkTrig.J131N2.Sin.out CRALP.BulkTrig.J131N3.Sin.out CRALP.BulkTrig.J131N4.Sin.out CRALP.BulkTrig.J131N5.Sin.out CRALP.BulkTrig.J131N7.Sin.out CRALP.BulkTrig.J131N8.Sin.out CRALP.BulkTrig.J131N9.Sin.out) lamBox131
    (esB true 131 (gdiv d131.im (twoV 131)) lamBox131)) (CRALP.NativeFormAttachment.hb046 true 131) :=
  hb_box true cmT131 pmpT131 lam131 esT131 (by decide +kernel)
noncomputable def rsB132 : Grid := gdiv d132.im (twoV 132)
def thB132 : Grid := thBox CRALP.BulkTrig.J132N2.Sin.out CRALP.BulkTrig.J132N3.Sin.out CRALP.BulkTrig.J132N4.Sin.out CRALP.BulkTrig.J132N5.Sin.out CRALP.BulkTrig.J132N7.Sin.out CRALP.BulkTrig.J132N8.Sin.out CRALP.BulkTrig.J132N9.Sin.out
noncomputable def aiB132 : Grid := aiBox false 132 rsB132 thB132
theorem ai132 : Encl aiB132 (CRALP.GammaEntries.AI false 132) := ai_box false rs132 th132
theorem hb132 : Encl (hbBox false 132 (cmBox false 132) (pmpBox false 132 CRALP.BulkTrig.J132N2.Cos.out CRALP.BulkTrig.J132N3.Cos.out CRALP.BulkTrig.J132N4.Cos.out CRALP.BulkTrig.J132N5.Cos.out CRALP.BulkTrig.J132N7.Cos.out CRALP.BulkTrig.J132N8.Cos.out CRALP.BulkTrig.J132N9.Cos.out CRALP.BulkTrig.J132N2.Sin.out CRALP.BulkTrig.J132N3.Sin.out CRALP.BulkTrig.J132N4.Sin.out CRALP.BulkTrig.J132N5.Sin.out CRALP.BulkTrig.J132N7.Sin.out CRALP.BulkTrig.J132N8.Sin.out CRALP.BulkTrig.J132N9.Sin.out) lamBox132
    (esB false 132 (gdiv d132.im (twoV 132)) lamBox132)) (CRALP.NativeFormAttachment.hb046 false 132) :=
  hb_box false cmF132 pmpF132 lam132 esF132 (by decide +kernel)
noncomputable def rsB133 : Grid := gdiv d133.im (twoV 133)
def thB133 : Grid := thBox CRALP.BulkTrig.J133N2.Sin.out CRALP.BulkTrig.J133N3.Sin.out CRALP.BulkTrig.J133N4.Sin.out CRALP.BulkTrig.J133N5.Sin.out CRALP.BulkTrig.J133N7.Sin.out CRALP.BulkTrig.J133N8.Sin.out CRALP.BulkTrig.J133N9.Sin.out
noncomputable def aiB133 : Grid := aiBox true 133 rsB133 thB133
theorem ai133 : Encl aiB133 (CRALP.GammaEntries.AI true 133) := ai_box true rs133 th133
theorem hb133 : Encl (hbBox true 133 (cmBox true 133) (pmpBox true 133 CRALP.BulkTrig.J133N2.Cos.out CRALP.BulkTrig.J133N3.Cos.out CRALP.BulkTrig.J133N4.Cos.out CRALP.BulkTrig.J133N5.Cos.out CRALP.BulkTrig.J133N7.Cos.out CRALP.BulkTrig.J133N8.Cos.out CRALP.BulkTrig.J133N9.Cos.out CRALP.BulkTrig.J133N2.Sin.out CRALP.BulkTrig.J133N3.Sin.out CRALP.BulkTrig.J133N4.Sin.out CRALP.BulkTrig.J133N5.Sin.out CRALP.BulkTrig.J133N7.Sin.out CRALP.BulkTrig.J133N8.Sin.out CRALP.BulkTrig.J133N9.Sin.out) lamBox133
    (esB true 133 (gdiv d133.im (twoV 133)) lamBox133)) (CRALP.NativeFormAttachment.hb046 true 133) :=
  hb_box true cmT133 pmpT133 lam133 esT133 (by decide +kernel)
noncomputable def rsB134 : Grid := gdiv d134.im (twoV 134)
def thB134 : Grid := thBox CRALP.BulkTrig.J134N2.Sin.out CRALP.BulkTrig.J134N3.Sin.out CRALP.BulkTrig.J134N4.Sin.out CRALP.BulkTrig.J134N5.Sin.out CRALP.BulkTrig.J134N7.Sin.out CRALP.BulkTrig.J134N8.Sin.out CRALP.BulkTrig.J134N9.Sin.out
noncomputable def aiB134 : Grid := aiBox false 134 rsB134 thB134
theorem ai134 : Encl aiB134 (CRALP.GammaEntries.AI false 134) := ai_box false rs134 th134
theorem hb134 : Encl (hbBox false 134 (cmBox false 134) (pmpBox false 134 CRALP.BulkTrig.J134N2.Cos.out CRALP.BulkTrig.J134N3.Cos.out CRALP.BulkTrig.J134N4.Cos.out CRALP.BulkTrig.J134N5.Cos.out CRALP.BulkTrig.J134N7.Cos.out CRALP.BulkTrig.J134N8.Cos.out CRALP.BulkTrig.J134N9.Cos.out CRALP.BulkTrig.J134N2.Sin.out CRALP.BulkTrig.J134N3.Sin.out CRALP.BulkTrig.J134N4.Sin.out CRALP.BulkTrig.J134N5.Sin.out CRALP.BulkTrig.J134N7.Sin.out CRALP.BulkTrig.J134N8.Sin.out CRALP.BulkTrig.J134N9.Sin.out) lamBox134
    (esB false 134 (gdiv d134.im (twoV 134)) lamBox134)) (CRALP.NativeFormAttachment.hb046 false 134) :=
  hb_box false cmF134 pmpF134 lam134 esF134 (by decide +kernel)
noncomputable def rsB135 : Grid := gdiv d135.im (twoV 135)
def thB135 : Grid := thBox CRALP.BulkTrig.J135N2.Sin.out CRALP.BulkTrig.J135N3.Sin.out CRALP.BulkTrig.J135N4.Sin.out CRALP.BulkTrig.J135N5.Sin.out CRALP.BulkTrig.J135N7.Sin.out CRALP.BulkTrig.J135N8.Sin.out CRALP.BulkTrig.J135N9.Sin.out
noncomputable def aiB135 : Grid := aiBox true 135 rsB135 thB135
theorem ai135 : Encl aiB135 (CRALP.GammaEntries.AI true 135) := ai_box true rs135 th135
theorem hb135 : Encl (hbBox true 135 (cmBox true 135) (pmpBox true 135 CRALP.BulkTrig.J135N2.Cos.out CRALP.BulkTrig.J135N3.Cos.out CRALP.BulkTrig.J135N4.Cos.out CRALP.BulkTrig.J135N5.Cos.out CRALP.BulkTrig.J135N7.Cos.out CRALP.BulkTrig.J135N8.Cos.out CRALP.BulkTrig.J135N9.Cos.out CRALP.BulkTrig.J135N2.Sin.out CRALP.BulkTrig.J135N3.Sin.out CRALP.BulkTrig.J135N4.Sin.out CRALP.BulkTrig.J135N5.Sin.out CRALP.BulkTrig.J135N7.Sin.out CRALP.BulkTrig.J135N8.Sin.out CRALP.BulkTrig.J135N9.Sin.out) lamBox135
    (esB true 135 (gdiv d135.im (twoV 135)) lamBox135)) (CRALP.NativeFormAttachment.hb046 true 135) :=
  hb_box true cmT135 pmpT135 lam135 esT135 (by decide +kernel)
noncomputable def rsB136 : Grid := gdiv d136.im (twoV 136)
def thB136 : Grid := thBox CRALP.BulkTrig.J136N2.Sin.out CRALP.BulkTrig.J136N3.Sin.out CRALP.BulkTrig.J136N4.Sin.out CRALP.BulkTrig.J136N5.Sin.out CRALP.BulkTrig.J136N7.Sin.out CRALP.BulkTrig.J136N8.Sin.out CRALP.BulkTrig.J136N9.Sin.out
noncomputable def aiB136 : Grid := aiBox false 136 rsB136 thB136
theorem ai136 : Encl aiB136 (CRALP.GammaEntries.AI false 136) := ai_box false rs136 th136
theorem hb136 : Encl (hbBox false 136 (cmBox false 136) (pmpBox false 136 CRALP.BulkTrig.J136N2.Cos.out CRALP.BulkTrig.J136N3.Cos.out CRALP.BulkTrig.J136N4.Cos.out CRALP.BulkTrig.J136N5.Cos.out CRALP.BulkTrig.J136N7.Cos.out CRALP.BulkTrig.J136N8.Cos.out CRALP.BulkTrig.J136N9.Cos.out CRALP.BulkTrig.J136N2.Sin.out CRALP.BulkTrig.J136N3.Sin.out CRALP.BulkTrig.J136N4.Sin.out CRALP.BulkTrig.J136N5.Sin.out CRALP.BulkTrig.J136N7.Sin.out CRALP.BulkTrig.J136N8.Sin.out CRALP.BulkTrig.J136N9.Sin.out) lamBox136
    (esB false 136 (gdiv d136.im (twoV 136)) lamBox136)) (CRALP.NativeFormAttachment.hb046 false 136) :=
  hb_box false cmF136 pmpF136 lam136 esF136 (by decide +kernel)
noncomputable def rsB137 : Grid := gdiv d137.im (twoV 137)
def thB137 : Grid := thBox CRALP.BulkTrig.J137N2.Sin.out CRALP.BulkTrig.J137N3.Sin.out CRALP.BulkTrig.J137N4.Sin.out CRALP.BulkTrig.J137N5.Sin.out CRALP.BulkTrig.J137N7.Sin.out CRALP.BulkTrig.J137N8.Sin.out CRALP.BulkTrig.J137N9.Sin.out
noncomputable def aiB137 : Grid := aiBox true 137 rsB137 thB137
theorem ai137 : Encl aiB137 (CRALP.GammaEntries.AI true 137) := ai_box true rs137 th137
theorem hb137 : Encl (hbBox true 137 (cmBox true 137) (pmpBox true 137 CRALP.BulkTrig.J137N2.Cos.out CRALP.BulkTrig.J137N3.Cos.out CRALP.BulkTrig.J137N4.Cos.out CRALP.BulkTrig.J137N5.Cos.out CRALP.BulkTrig.J137N7.Cos.out CRALP.BulkTrig.J137N8.Cos.out CRALP.BulkTrig.J137N9.Cos.out CRALP.BulkTrig.J137N2.Sin.out CRALP.BulkTrig.J137N3.Sin.out CRALP.BulkTrig.J137N4.Sin.out CRALP.BulkTrig.J137N5.Sin.out CRALP.BulkTrig.J137N7.Sin.out CRALP.BulkTrig.J137N8.Sin.out CRALP.BulkTrig.J137N9.Sin.out) lamBox137
    (esB true 137 (gdiv d137.im (twoV 137)) lamBox137)) (CRALP.NativeFormAttachment.hb046 true 137) :=
  hb_box true cmT137 pmpT137 lam137 esT137 (by decide +kernel)
noncomputable def rsB138 : Grid := gdiv d138.im (twoV 138)
def thB138 : Grid := thBox CRALP.BulkTrig.J138N2.Sin.out CRALP.BulkTrig.J138N3.Sin.out CRALP.BulkTrig.J138N4.Sin.out CRALP.BulkTrig.J138N5.Sin.out CRALP.BulkTrig.J138N7.Sin.out CRALP.BulkTrig.J138N8.Sin.out CRALP.BulkTrig.J138N9.Sin.out
noncomputable def aiB138 : Grid := aiBox false 138 rsB138 thB138
theorem ai138 : Encl aiB138 (CRALP.GammaEntries.AI false 138) := ai_box false rs138 th138
theorem hb138 : Encl (hbBox false 138 (cmBox false 138) (pmpBox false 138 CRALP.BulkTrig.J138N2.Cos.out CRALP.BulkTrig.J138N3.Cos.out CRALP.BulkTrig.J138N4.Cos.out CRALP.BulkTrig.J138N5.Cos.out CRALP.BulkTrig.J138N7.Cos.out CRALP.BulkTrig.J138N8.Cos.out CRALP.BulkTrig.J138N9.Cos.out CRALP.BulkTrig.J138N2.Sin.out CRALP.BulkTrig.J138N3.Sin.out CRALP.BulkTrig.J138N4.Sin.out CRALP.BulkTrig.J138N5.Sin.out CRALP.BulkTrig.J138N7.Sin.out CRALP.BulkTrig.J138N8.Sin.out CRALP.BulkTrig.J138N9.Sin.out) lamBox138
    (esB false 138 (gdiv d138.im (twoV 138)) lamBox138)) (CRALP.NativeFormAttachment.hb046 false 138) :=
  hb_box false cmF138 pmpF138 lam138 esF138 (by decide +kernel)
noncomputable def rsB139 : Grid := gdiv d139.im (twoV 139)
def thB139 : Grid := thBox CRALP.BulkTrig.J139N2.Sin.out CRALP.BulkTrig.J139N3.Sin.out CRALP.BulkTrig.J139N4.Sin.out CRALP.BulkTrig.J139N5.Sin.out CRALP.BulkTrig.J139N7.Sin.out CRALP.BulkTrig.J139N8.Sin.out CRALP.BulkTrig.J139N9.Sin.out
noncomputable def aiB139 : Grid := aiBox true 139 rsB139 thB139
theorem ai139 : Encl aiB139 (CRALP.GammaEntries.AI true 139) := ai_box true rs139 th139
theorem hb139 : Encl (hbBox true 139 (cmBox true 139) (pmpBox true 139 CRALP.BulkTrig.J139N2.Cos.out CRALP.BulkTrig.J139N3.Cos.out CRALP.BulkTrig.J139N4.Cos.out CRALP.BulkTrig.J139N5.Cos.out CRALP.BulkTrig.J139N7.Cos.out CRALP.BulkTrig.J139N8.Cos.out CRALP.BulkTrig.J139N9.Cos.out CRALP.BulkTrig.J139N2.Sin.out CRALP.BulkTrig.J139N3.Sin.out CRALP.BulkTrig.J139N4.Sin.out CRALP.BulkTrig.J139N5.Sin.out CRALP.BulkTrig.J139N7.Sin.out CRALP.BulkTrig.J139N8.Sin.out CRALP.BulkTrig.J139N9.Sin.out) lamBox139
    (esB true 139 (gdiv d139.im (twoV 139)) lamBox139)) (CRALP.NativeFormAttachment.hb046 true 139) :=
  hb_box true cmT139 pmpT139 lam139 esT139 (by decide +kernel)
noncomputable def rsB140 : Grid := gdiv d140.im (twoV 140)
def thB140 : Grid := thBox CRALP.BulkTrig.J140N2.Sin.out CRALP.BulkTrig.J140N3.Sin.out CRALP.BulkTrig.J140N4.Sin.out CRALP.BulkTrig.J140N5.Sin.out CRALP.BulkTrig.J140N7.Sin.out CRALP.BulkTrig.J140N8.Sin.out CRALP.BulkTrig.J140N9.Sin.out
noncomputable def aiB140 : Grid := aiBox false 140 rsB140 thB140
theorem ai140 : Encl aiB140 (CRALP.GammaEntries.AI false 140) := ai_box false rs140 th140
theorem hb140 : Encl (hbBox false 140 (cmBox false 140) (pmpBox false 140 CRALP.BulkTrig.J140N2.Cos.out CRALP.BulkTrig.J140N3.Cos.out CRALP.BulkTrig.J140N4.Cos.out CRALP.BulkTrig.J140N5.Cos.out CRALP.BulkTrig.J140N7.Cos.out CRALP.BulkTrig.J140N8.Cos.out CRALP.BulkTrig.J140N9.Cos.out CRALP.BulkTrig.J140N2.Sin.out CRALP.BulkTrig.J140N3.Sin.out CRALP.BulkTrig.J140N4.Sin.out CRALP.BulkTrig.J140N5.Sin.out CRALP.BulkTrig.J140N7.Sin.out CRALP.BulkTrig.J140N8.Sin.out CRALP.BulkTrig.J140N9.Sin.out) lamBox140
    (esB false 140 (gdiv d140.im (twoV 140)) lamBox140)) (CRALP.NativeFormAttachment.hb046 false 140) :=
  hb_box false cmF140 pmpF140 lam140 esF140 (by decide +kernel)
noncomputable def rsB141 : Grid := gdiv d141.im (twoV 141)
def thB141 : Grid := thBox CRALP.BulkTrig.J141N2.Sin.out CRALP.BulkTrig.J141N3.Sin.out CRALP.BulkTrig.J141N4.Sin.out CRALP.BulkTrig.J141N5.Sin.out CRALP.BulkTrig.J141N7.Sin.out CRALP.BulkTrig.J141N8.Sin.out CRALP.BulkTrig.J141N9.Sin.out
noncomputable def aiB141 : Grid := aiBox true 141 rsB141 thB141
theorem ai141 : Encl aiB141 (CRALP.GammaEntries.AI true 141) := ai_box true rs141 th141
theorem hb141 : Encl (hbBox true 141 (cmBox true 141) (pmpBox true 141 CRALP.BulkTrig.J141N2.Cos.out CRALP.BulkTrig.J141N3.Cos.out CRALP.BulkTrig.J141N4.Cos.out CRALP.BulkTrig.J141N5.Cos.out CRALP.BulkTrig.J141N7.Cos.out CRALP.BulkTrig.J141N8.Cos.out CRALP.BulkTrig.J141N9.Cos.out CRALP.BulkTrig.J141N2.Sin.out CRALP.BulkTrig.J141N3.Sin.out CRALP.BulkTrig.J141N4.Sin.out CRALP.BulkTrig.J141N5.Sin.out CRALP.BulkTrig.J141N7.Sin.out CRALP.BulkTrig.J141N8.Sin.out CRALP.BulkTrig.J141N9.Sin.out) lamBox141
    (esB true 141 (gdiv d141.im (twoV 141)) lamBox141)) (CRALP.NativeFormAttachment.hb046 true 141) :=
  hb_box true cmT141 pmpT141 lam141 esT141 (by decide +kernel)
noncomputable def rsB142 : Grid := gdiv d142.im (twoV 142)
def thB142 : Grid := thBox CRALP.BulkTrig.J142N2.Sin.out CRALP.BulkTrig.J142N3.Sin.out CRALP.BulkTrig.J142N4.Sin.out CRALP.BulkTrig.J142N5.Sin.out CRALP.BulkTrig.J142N7.Sin.out CRALP.BulkTrig.J142N8.Sin.out CRALP.BulkTrig.J142N9.Sin.out
noncomputable def aiB142 : Grid := aiBox false 142 rsB142 thB142
theorem ai142 : Encl aiB142 (CRALP.GammaEntries.AI false 142) := ai_box false rs142 th142
theorem hb142 : Encl (hbBox false 142 (cmBox false 142) (pmpBox false 142 CRALP.BulkTrig.J142N2.Cos.out CRALP.BulkTrig.J142N3.Cos.out CRALP.BulkTrig.J142N4.Cos.out CRALP.BulkTrig.J142N5.Cos.out CRALP.BulkTrig.J142N7.Cos.out CRALP.BulkTrig.J142N8.Cos.out CRALP.BulkTrig.J142N9.Cos.out CRALP.BulkTrig.J142N2.Sin.out CRALP.BulkTrig.J142N3.Sin.out CRALP.BulkTrig.J142N4.Sin.out CRALP.BulkTrig.J142N5.Sin.out CRALP.BulkTrig.J142N7.Sin.out CRALP.BulkTrig.J142N8.Sin.out CRALP.BulkTrig.J142N9.Sin.out) lamBox142
    (esB false 142 (gdiv d142.im (twoV 142)) lamBox142)) (CRALP.NativeFormAttachment.hb046 false 142) :=
  hb_box false cmF142 pmpF142 lam142 esF142 (by decide +kernel)
noncomputable def rsB143 : Grid := gdiv d143.im (twoV 143)
def thB143 : Grid := thBox CRALP.BulkTrig.J143N2.Sin.out CRALP.BulkTrig.J143N3.Sin.out CRALP.BulkTrig.J143N4.Sin.out CRALP.BulkTrig.J143N5.Sin.out CRALP.BulkTrig.J143N7.Sin.out CRALP.BulkTrig.J143N8.Sin.out CRALP.BulkTrig.J143N9.Sin.out
noncomputable def aiB143 : Grid := aiBox true 143 rsB143 thB143
theorem ai143 : Encl aiB143 (CRALP.GammaEntries.AI true 143) := ai_box true rs143 th143
theorem hb143 : Encl (hbBox true 143 (cmBox true 143) (pmpBox true 143 CRALP.BulkTrig.J143N2.Cos.out CRALP.BulkTrig.J143N3.Cos.out CRALP.BulkTrig.J143N4.Cos.out CRALP.BulkTrig.J143N5.Cos.out CRALP.BulkTrig.J143N7.Cos.out CRALP.BulkTrig.J143N8.Cos.out CRALP.BulkTrig.J143N9.Cos.out CRALP.BulkTrig.J143N2.Sin.out CRALP.BulkTrig.J143N3.Sin.out CRALP.BulkTrig.J143N4.Sin.out CRALP.BulkTrig.J143N5.Sin.out CRALP.BulkTrig.J143N7.Sin.out CRALP.BulkTrig.J143N8.Sin.out CRALP.BulkTrig.J143N9.Sin.out) lamBox143
    (esB true 143 (gdiv d143.im (twoV 143)) lamBox143)) (CRALP.NativeFormAttachment.hb046 true 143) :=
  hb_box true cmT143 pmpT143 lam143 esT143 (by decide +kernel)
noncomputable def rsB144 : Grid := gdiv d144.im (twoV 144)
def thB144 : Grid := thBox CRALP.BulkTrig.J144N2.Sin.out CRALP.BulkTrig.J144N3.Sin.out CRALP.BulkTrig.J144N4.Sin.out CRALP.BulkTrig.J144N5.Sin.out CRALP.BulkTrig.J144N7.Sin.out CRALP.BulkTrig.J144N8.Sin.out CRALP.BulkTrig.J144N9.Sin.out
noncomputable def aiB144 : Grid := aiBox false 144 rsB144 thB144
theorem ai144 : Encl aiB144 (CRALP.GammaEntries.AI false 144) := ai_box false rs144 th144
theorem hb144 : Encl (hbBox false 144 (cmBox false 144) (pmpBox false 144 CRALP.BulkTrig.J144N2.Cos.out CRALP.BulkTrig.J144N3.Cos.out CRALP.BulkTrig.J144N4.Cos.out CRALP.BulkTrig.J144N5.Cos.out CRALP.BulkTrig.J144N7.Cos.out CRALP.BulkTrig.J144N8.Cos.out CRALP.BulkTrig.J144N9.Cos.out CRALP.BulkTrig.J144N2.Sin.out CRALP.BulkTrig.J144N3.Sin.out CRALP.BulkTrig.J144N4.Sin.out CRALP.BulkTrig.J144N5.Sin.out CRALP.BulkTrig.J144N7.Sin.out CRALP.BulkTrig.J144N8.Sin.out CRALP.BulkTrig.J144N9.Sin.out) lamBox144
    (esB false 144 (gdiv d144.im (twoV 144)) lamBox144)) (CRALP.NativeFormAttachment.hb046 false 144) :=
  hb_box false cmF144 pmpF144 lam144 esF144 (by decide +kernel)
noncomputable def rsB145 : Grid := gdiv d145.im (twoV 145)
def thB145 : Grid := thBox CRALP.BulkTrig.J145N2.Sin.out CRALP.BulkTrig.J145N3.Sin.out CRALP.BulkTrig.J145N4.Sin.out CRALP.BulkTrig.J145N5.Sin.out CRALP.BulkTrig.J145N7.Sin.out CRALP.BulkTrig.J145N8.Sin.out CRALP.BulkTrig.J145N9.Sin.out
noncomputable def aiB145 : Grid := aiBox true 145 rsB145 thB145
theorem ai145 : Encl aiB145 (CRALP.GammaEntries.AI true 145) := ai_box true rs145 th145
theorem hb145 : Encl (hbBox true 145 (cmBox true 145) (pmpBox true 145 CRALP.BulkTrig.J145N2.Cos.out CRALP.BulkTrig.J145N3.Cos.out CRALP.BulkTrig.J145N4.Cos.out CRALP.BulkTrig.J145N5.Cos.out CRALP.BulkTrig.J145N7.Cos.out CRALP.BulkTrig.J145N8.Cos.out CRALP.BulkTrig.J145N9.Cos.out CRALP.BulkTrig.J145N2.Sin.out CRALP.BulkTrig.J145N3.Sin.out CRALP.BulkTrig.J145N4.Sin.out CRALP.BulkTrig.J145N5.Sin.out CRALP.BulkTrig.J145N7.Sin.out CRALP.BulkTrig.J145N8.Sin.out CRALP.BulkTrig.J145N9.Sin.out) lamBox145
    (esB true 145 (gdiv d145.im (twoV 145)) lamBox145)) (CRALP.NativeFormAttachment.hb046 true 145) :=
  hb_box true cmT145 pmpT145 lam145 esT145 (by decide +kernel)
noncomputable def rsB146 : Grid := gdiv d146.im (twoV 146)
def thB146 : Grid := thBox CRALP.BulkTrig.J146N2.Sin.out CRALP.BulkTrig.J146N3.Sin.out CRALP.BulkTrig.J146N4.Sin.out CRALP.BulkTrig.J146N5.Sin.out CRALP.BulkTrig.J146N7.Sin.out CRALP.BulkTrig.J146N8.Sin.out CRALP.BulkTrig.J146N9.Sin.out
noncomputable def aiB146 : Grid := aiBox false 146 rsB146 thB146
theorem ai146 : Encl aiB146 (CRALP.GammaEntries.AI false 146) := ai_box false rs146 th146
theorem hb146 : Encl (hbBox false 146 (cmBox false 146) (pmpBox false 146 CRALP.BulkTrig.J146N2.Cos.out CRALP.BulkTrig.J146N3.Cos.out CRALP.BulkTrig.J146N4.Cos.out CRALP.BulkTrig.J146N5.Cos.out CRALP.BulkTrig.J146N7.Cos.out CRALP.BulkTrig.J146N8.Cos.out CRALP.BulkTrig.J146N9.Cos.out CRALP.BulkTrig.J146N2.Sin.out CRALP.BulkTrig.J146N3.Sin.out CRALP.BulkTrig.J146N4.Sin.out CRALP.BulkTrig.J146N5.Sin.out CRALP.BulkTrig.J146N7.Sin.out CRALP.BulkTrig.J146N8.Sin.out CRALP.BulkTrig.J146N9.Sin.out) lamBox146
    (esB false 146 (gdiv d146.im (twoV 146)) lamBox146)) (CRALP.NativeFormAttachment.hb046 false 146) :=
  hb_box false cmF146 pmpF146 lam146 esF146 (by decide +kernel)
noncomputable def rsB147 : Grid := gdiv d147.im (twoV 147)
def thB147 : Grid := thBox CRALP.BulkTrig.J147N2.Sin.out CRALP.BulkTrig.J147N3.Sin.out CRALP.BulkTrig.J147N4.Sin.out CRALP.BulkTrig.J147N5.Sin.out CRALP.BulkTrig.J147N7.Sin.out CRALP.BulkTrig.J147N8.Sin.out CRALP.BulkTrig.J147N9.Sin.out
noncomputable def aiB147 : Grid := aiBox true 147 rsB147 thB147
theorem ai147 : Encl aiB147 (CRALP.GammaEntries.AI true 147) := ai_box true rs147 th147
theorem hb147 : Encl (hbBox true 147 (cmBox true 147) (pmpBox true 147 CRALP.BulkTrig.J147N2.Cos.out CRALP.BulkTrig.J147N3.Cos.out CRALP.BulkTrig.J147N4.Cos.out CRALP.BulkTrig.J147N5.Cos.out CRALP.BulkTrig.J147N7.Cos.out CRALP.BulkTrig.J147N8.Cos.out CRALP.BulkTrig.J147N9.Cos.out CRALP.BulkTrig.J147N2.Sin.out CRALP.BulkTrig.J147N3.Sin.out CRALP.BulkTrig.J147N4.Sin.out CRALP.BulkTrig.J147N5.Sin.out CRALP.BulkTrig.J147N7.Sin.out CRALP.BulkTrig.J147N8.Sin.out CRALP.BulkTrig.J147N9.Sin.out) lamBox147
    (esB true 147 (gdiv d147.im (twoV 147)) lamBox147)) (CRALP.NativeFormAttachment.hb046 true 147) :=
  hb_box true cmT147 pmpT147 lam147 esT147 (by decide +kernel)
noncomputable def rsB148 : Grid := gdiv d148.im (twoV 148)
def thB148 : Grid := thBox CRALP.BulkTrig.J148N2.Sin.out CRALP.BulkTrig.J148N3.Sin.out CRALP.BulkTrig.J148N4.Sin.out CRALP.BulkTrig.J148N5.Sin.out CRALP.BulkTrig.J148N7.Sin.out CRALP.BulkTrig.J148N8.Sin.out CRALP.BulkTrig.J148N9.Sin.out
noncomputable def aiB148 : Grid := aiBox false 148 rsB148 thB148
theorem ai148 : Encl aiB148 (CRALP.GammaEntries.AI false 148) := ai_box false rs148 th148
theorem hb148 : Encl (hbBox false 148 (cmBox false 148) (pmpBox false 148 CRALP.BulkTrig.J148N2.Cos.out CRALP.BulkTrig.J148N3.Cos.out CRALP.BulkTrig.J148N4.Cos.out CRALP.BulkTrig.J148N5.Cos.out CRALP.BulkTrig.J148N7.Cos.out CRALP.BulkTrig.J148N8.Cos.out CRALP.BulkTrig.J148N9.Cos.out CRALP.BulkTrig.J148N2.Sin.out CRALP.BulkTrig.J148N3.Sin.out CRALP.BulkTrig.J148N4.Sin.out CRALP.BulkTrig.J148N5.Sin.out CRALP.BulkTrig.J148N7.Sin.out CRALP.BulkTrig.J148N8.Sin.out CRALP.BulkTrig.J148N9.Sin.out) lamBox148
    (esB false 148 (gdiv d148.im (twoV 148)) lamBox148)) (CRALP.NativeFormAttachment.hb046 false 148) :=
  hb_box false cmF148 pmpF148 lam148 esF148 (by decide +kernel)
noncomputable def rsB149 : Grid := gdiv d149.im (twoV 149)
def thB149 : Grid := thBox CRALP.BulkTrig.J149N2.Sin.out CRALP.BulkTrig.J149N3.Sin.out CRALP.BulkTrig.J149N4.Sin.out CRALP.BulkTrig.J149N5.Sin.out CRALP.BulkTrig.J149N7.Sin.out CRALP.BulkTrig.J149N8.Sin.out CRALP.BulkTrig.J149N9.Sin.out
noncomputable def aiB149 : Grid := aiBox true 149 rsB149 thB149
theorem ai149 : Encl aiB149 (CRALP.GammaEntries.AI true 149) := ai_box true rs149 th149
theorem hb149 : Encl (hbBox true 149 (cmBox true 149) (pmpBox true 149 CRALP.BulkTrig.J149N2.Cos.out CRALP.BulkTrig.J149N3.Cos.out CRALP.BulkTrig.J149N4.Cos.out CRALP.BulkTrig.J149N5.Cos.out CRALP.BulkTrig.J149N7.Cos.out CRALP.BulkTrig.J149N8.Cos.out CRALP.BulkTrig.J149N9.Cos.out CRALP.BulkTrig.J149N2.Sin.out CRALP.BulkTrig.J149N3.Sin.out CRALP.BulkTrig.J149N4.Sin.out CRALP.BulkTrig.J149N5.Sin.out CRALP.BulkTrig.J149N7.Sin.out CRALP.BulkTrig.J149N8.Sin.out CRALP.BulkTrig.J149N9.Sin.out) lamBox149
    (esB true 149 (gdiv d149.im (twoV 149)) lamBox149)) (CRALP.NativeFormAttachment.hb046 true 149) :=
  hb_box true cmT149 pmpT149 lam149 esT149 (by decide +kernel)
noncomputable def rsB150 : Grid := gdiv d150.im (twoV 150)
def thB150 : Grid := thBox CRALP.BulkTrig.J150N2.Sin.out CRALP.BulkTrig.J150N3.Sin.out CRALP.BulkTrig.J150N4.Sin.out CRALP.BulkTrig.J150N5.Sin.out CRALP.BulkTrig.J150N7.Sin.out CRALP.BulkTrig.J150N8.Sin.out CRALP.BulkTrig.J150N9.Sin.out
noncomputable def aiB150 : Grid := aiBox false 150 rsB150 thB150
theorem ai150 : Encl aiB150 (CRALP.GammaEntries.AI false 150) := ai_box false rs150 th150
theorem hb150 : Encl (hbBox false 150 (cmBox false 150) (pmpBox false 150 CRALP.BulkTrig.J150N2.Cos.out CRALP.BulkTrig.J150N3.Cos.out CRALP.BulkTrig.J150N4.Cos.out CRALP.BulkTrig.J150N5.Cos.out CRALP.BulkTrig.J150N7.Cos.out CRALP.BulkTrig.J150N8.Cos.out CRALP.BulkTrig.J150N9.Cos.out CRALP.BulkTrig.J150N2.Sin.out CRALP.BulkTrig.J150N3.Sin.out CRALP.BulkTrig.J150N4.Sin.out CRALP.BulkTrig.J150N5.Sin.out CRALP.BulkTrig.J150N7.Sin.out CRALP.BulkTrig.J150N8.Sin.out CRALP.BulkTrig.J150N9.Sin.out) lamBox150
    (esB false 150 (gdiv d150.im (twoV 150)) lamBox150)) (CRALP.NativeFormAttachment.hb046 false 150) :=
  hb_box false cmF150 pmpF150 lam150 esF150 (by decide +kernel)
noncomputable def rsB151 : Grid := gdiv d151.im (twoV 151)
def thB151 : Grid := thBox CRALP.BulkTrig.J151N2.Sin.out CRALP.BulkTrig.J151N3.Sin.out CRALP.BulkTrig.J151N4.Sin.out CRALP.BulkTrig.J151N5.Sin.out CRALP.BulkTrig.J151N7.Sin.out CRALP.BulkTrig.J151N8.Sin.out CRALP.BulkTrig.J151N9.Sin.out
noncomputable def aiB151 : Grid := aiBox true 151 rsB151 thB151
theorem ai151 : Encl aiB151 (CRALP.GammaEntries.AI true 151) := ai_box true rs151 th151
theorem hb151 : Encl (hbBox true 151 (cmBox true 151) (pmpBox true 151 CRALP.BulkTrig.J151N2.Cos.out CRALP.BulkTrig.J151N3.Cos.out CRALP.BulkTrig.J151N4.Cos.out CRALP.BulkTrig.J151N5.Cos.out CRALP.BulkTrig.J151N7.Cos.out CRALP.BulkTrig.J151N8.Cos.out CRALP.BulkTrig.J151N9.Cos.out CRALP.BulkTrig.J151N2.Sin.out CRALP.BulkTrig.J151N3.Sin.out CRALP.BulkTrig.J151N4.Sin.out CRALP.BulkTrig.J151N5.Sin.out CRALP.BulkTrig.J151N7.Sin.out CRALP.BulkTrig.J151N8.Sin.out CRALP.BulkTrig.J151N9.Sin.out) lamBox151
    (esB true 151 (gdiv d151.im (twoV 151)) lamBox151)) (CRALP.NativeFormAttachment.hb046 true 151) :=
  hb_box true cmT151 pmpT151 lam151 esT151 (by decide +kernel)
noncomputable def rsB152 : Grid := gdiv d152.im (twoV 152)
def thB152 : Grid := thBox CRALP.BulkTrig.J152N2.Sin.out CRALP.BulkTrig.J152N3.Sin.out CRALP.BulkTrig.J152N4.Sin.out CRALP.BulkTrig.J152N5.Sin.out CRALP.BulkTrig.J152N7.Sin.out CRALP.BulkTrig.J152N8.Sin.out CRALP.BulkTrig.J152N9.Sin.out
noncomputable def aiB152 : Grid := aiBox false 152 rsB152 thB152
theorem ai152 : Encl aiB152 (CRALP.GammaEntries.AI false 152) := ai_box false rs152 th152
theorem hb152 : Encl (hbBox false 152 (cmBox false 152) (pmpBox false 152 CRALP.BulkTrig.J152N2.Cos.out CRALP.BulkTrig.J152N3.Cos.out CRALP.BulkTrig.J152N4.Cos.out CRALP.BulkTrig.J152N5.Cos.out CRALP.BulkTrig.J152N7.Cos.out CRALP.BulkTrig.J152N8.Cos.out CRALP.BulkTrig.J152N9.Cos.out CRALP.BulkTrig.J152N2.Sin.out CRALP.BulkTrig.J152N3.Sin.out CRALP.BulkTrig.J152N4.Sin.out CRALP.BulkTrig.J152N5.Sin.out CRALP.BulkTrig.J152N7.Sin.out CRALP.BulkTrig.J152N8.Sin.out CRALP.BulkTrig.J152N9.Sin.out) lamBox152
    (esB false 152 (gdiv d152.im (twoV 152)) lamBox152)) (CRALP.NativeFormAttachment.hb046 false 152) :=
  hb_box false cmF152 pmpF152 lam152 esF152 (by decide +kernel)
noncomputable def rsB153 : Grid := gdiv d153.im (twoV 153)
def thB153 : Grid := thBox CRALP.BulkTrig.J153N2.Sin.out CRALP.BulkTrig.J153N3.Sin.out CRALP.BulkTrig.J153N4.Sin.out CRALP.BulkTrig.J153N5.Sin.out CRALP.BulkTrig.J153N7.Sin.out CRALP.BulkTrig.J153N8.Sin.out CRALP.BulkTrig.J153N9.Sin.out
noncomputable def aiB153 : Grid := aiBox true 153 rsB153 thB153
theorem ai153 : Encl aiB153 (CRALP.GammaEntries.AI true 153) := ai_box true rs153 th153
theorem hb153 : Encl (hbBox true 153 (cmBox true 153) (pmpBox true 153 CRALP.BulkTrig.J153N2.Cos.out CRALP.BulkTrig.J153N3.Cos.out CRALP.BulkTrig.J153N4.Cos.out CRALP.BulkTrig.J153N5.Cos.out CRALP.BulkTrig.J153N7.Cos.out CRALP.BulkTrig.J153N8.Cos.out CRALP.BulkTrig.J153N9.Cos.out CRALP.BulkTrig.J153N2.Sin.out CRALP.BulkTrig.J153N3.Sin.out CRALP.BulkTrig.J153N4.Sin.out CRALP.BulkTrig.J153N5.Sin.out CRALP.BulkTrig.J153N7.Sin.out CRALP.BulkTrig.J153N8.Sin.out CRALP.BulkTrig.J153N9.Sin.out) lamBox153
    (esB true 153 (gdiv d153.im (twoV 153)) lamBox153)) (CRALP.NativeFormAttachment.hb046 true 153) :=
  hb_box true cmT153 pmpT153 lam153 esT153 (by decide +kernel)
noncomputable def rsB154 : Grid := gdiv d154.im (twoV 154)
def thB154 : Grid := thBox CRALP.BulkTrig.J154N2.Sin.out CRALP.BulkTrig.J154N3.Sin.out CRALP.BulkTrig.J154N4.Sin.out CRALP.BulkTrig.J154N5.Sin.out CRALP.BulkTrig.J154N7.Sin.out CRALP.BulkTrig.J154N8.Sin.out CRALP.BulkTrig.J154N9.Sin.out
noncomputable def aiB154 : Grid := aiBox false 154 rsB154 thB154
theorem ai154 : Encl aiB154 (CRALP.GammaEntries.AI false 154) := ai_box false rs154 th154
theorem hb154 : Encl (hbBox false 154 (cmBox false 154) (pmpBox false 154 CRALP.BulkTrig.J154N2.Cos.out CRALP.BulkTrig.J154N3.Cos.out CRALP.BulkTrig.J154N4.Cos.out CRALP.BulkTrig.J154N5.Cos.out CRALP.BulkTrig.J154N7.Cos.out CRALP.BulkTrig.J154N8.Cos.out CRALP.BulkTrig.J154N9.Cos.out CRALP.BulkTrig.J154N2.Sin.out CRALP.BulkTrig.J154N3.Sin.out CRALP.BulkTrig.J154N4.Sin.out CRALP.BulkTrig.J154N5.Sin.out CRALP.BulkTrig.J154N7.Sin.out CRALP.BulkTrig.J154N8.Sin.out CRALP.BulkTrig.J154N9.Sin.out) lamBox154
    (esB false 154 (gdiv d154.im (twoV 154)) lamBox154)) (CRALP.NativeFormAttachment.hb046 false 154) :=
  hb_box false cmF154 pmpF154 lam154 esF154 (by decide +kernel)
noncomputable def rsB155 : Grid := gdiv d155.im (twoV 155)
def thB155 : Grid := thBox CRALP.BulkTrig.J155N2.Sin.out CRALP.BulkTrig.J155N3.Sin.out CRALP.BulkTrig.J155N4.Sin.out CRALP.BulkTrig.J155N5.Sin.out CRALP.BulkTrig.J155N7.Sin.out CRALP.BulkTrig.J155N8.Sin.out CRALP.BulkTrig.J155N9.Sin.out
noncomputable def aiB155 : Grid := aiBox true 155 rsB155 thB155
theorem ai155 : Encl aiB155 (CRALP.GammaEntries.AI true 155) := ai_box true rs155 th155
theorem hb155 : Encl (hbBox true 155 (cmBox true 155) (pmpBox true 155 CRALP.BulkTrig.J155N2.Cos.out CRALP.BulkTrig.J155N3.Cos.out CRALP.BulkTrig.J155N4.Cos.out CRALP.BulkTrig.J155N5.Cos.out CRALP.BulkTrig.J155N7.Cos.out CRALP.BulkTrig.J155N8.Cos.out CRALP.BulkTrig.J155N9.Cos.out CRALP.BulkTrig.J155N2.Sin.out CRALP.BulkTrig.J155N3.Sin.out CRALP.BulkTrig.J155N4.Sin.out CRALP.BulkTrig.J155N5.Sin.out CRALP.BulkTrig.J155N7.Sin.out CRALP.BulkTrig.J155N8.Sin.out CRALP.BulkTrig.J155N9.Sin.out) lamBox155
    (esB true 155 (gdiv d155.im (twoV 155)) lamBox155)) (CRALP.NativeFormAttachment.hb046 true 155) :=
  hb_box true cmT155 pmpT155 lam155 esT155 (by decide +kernel)
noncomputable def rsB156 : Grid := gdiv d156.im (twoV 156)
def thB156 : Grid := thBox CRALP.BulkTrig.J156N2.Sin.out CRALP.BulkTrig.J156N3.Sin.out CRALP.BulkTrig.J156N4.Sin.out CRALP.BulkTrig.J156N5.Sin.out CRALP.BulkTrig.J156N7.Sin.out CRALP.BulkTrig.J156N8.Sin.out CRALP.BulkTrig.J156N9.Sin.out
noncomputable def aiB156 : Grid := aiBox false 156 rsB156 thB156
theorem ai156 : Encl aiB156 (CRALP.GammaEntries.AI false 156) := ai_box false rs156 th156
theorem hb156 : Encl (hbBox false 156 (cmBox false 156) (pmpBox false 156 CRALP.BulkTrig.J156N2.Cos.out CRALP.BulkTrig.J156N3.Cos.out CRALP.BulkTrig.J156N4.Cos.out CRALP.BulkTrig.J156N5.Cos.out CRALP.BulkTrig.J156N7.Cos.out CRALP.BulkTrig.J156N8.Cos.out CRALP.BulkTrig.J156N9.Cos.out CRALP.BulkTrig.J156N2.Sin.out CRALP.BulkTrig.J156N3.Sin.out CRALP.BulkTrig.J156N4.Sin.out CRALP.BulkTrig.J156N5.Sin.out CRALP.BulkTrig.J156N7.Sin.out CRALP.BulkTrig.J156N8.Sin.out CRALP.BulkTrig.J156N9.Sin.out) lamBox156
    (esB false 156 (gdiv d156.im (twoV 156)) lamBox156)) (CRALP.NativeFormAttachment.hb046 false 156) :=
  hb_box false cmF156 pmpF156 lam156 esF156 (by decide +kernel)
noncomputable def rsB157 : Grid := gdiv d157.im (twoV 157)
def thB157 : Grid := thBox CRALP.BulkTrig.J157N2.Sin.out CRALP.BulkTrig.J157N3.Sin.out CRALP.BulkTrig.J157N4.Sin.out CRALP.BulkTrig.J157N5.Sin.out CRALP.BulkTrig.J157N7.Sin.out CRALP.BulkTrig.J157N8.Sin.out CRALP.BulkTrig.J157N9.Sin.out
noncomputable def aiB157 : Grid := aiBox true 157 rsB157 thB157
theorem ai157 : Encl aiB157 (CRALP.GammaEntries.AI true 157) := ai_box true rs157 th157
theorem hb157 : Encl (hbBox true 157 (cmBox true 157) (pmpBox true 157 CRALP.BulkTrig.J157N2.Cos.out CRALP.BulkTrig.J157N3.Cos.out CRALP.BulkTrig.J157N4.Cos.out CRALP.BulkTrig.J157N5.Cos.out CRALP.BulkTrig.J157N7.Cos.out CRALP.BulkTrig.J157N8.Cos.out CRALP.BulkTrig.J157N9.Cos.out CRALP.BulkTrig.J157N2.Sin.out CRALP.BulkTrig.J157N3.Sin.out CRALP.BulkTrig.J157N4.Sin.out CRALP.BulkTrig.J157N5.Sin.out CRALP.BulkTrig.J157N7.Sin.out CRALP.BulkTrig.J157N8.Sin.out CRALP.BulkTrig.J157N9.Sin.out) lamBox157
    (esB true 157 (gdiv d157.im (twoV 157)) lamBox157)) (CRALP.NativeFormAttachment.hb046 true 157) :=
  hb_box true cmT157 pmpT157 lam157 esT157 (by decide +kernel)
noncomputable def rsB158 : Grid := gdiv d158.im (twoV 158)
def thB158 : Grid := thBox CRALP.BulkTrig.J158N2.Sin.out CRALP.BulkTrig.J158N3.Sin.out CRALP.BulkTrig.J158N4.Sin.out CRALP.BulkTrig.J158N5.Sin.out CRALP.BulkTrig.J158N7.Sin.out CRALP.BulkTrig.J158N8.Sin.out CRALP.BulkTrig.J158N9.Sin.out
noncomputable def aiB158 : Grid := aiBox false 158 rsB158 thB158
theorem ai158 : Encl aiB158 (CRALP.GammaEntries.AI false 158) := ai_box false rs158 th158
theorem hb158 : Encl (hbBox false 158 (cmBox false 158) (pmpBox false 158 CRALP.BulkTrig.J158N2.Cos.out CRALP.BulkTrig.J158N3.Cos.out CRALP.BulkTrig.J158N4.Cos.out CRALP.BulkTrig.J158N5.Cos.out CRALP.BulkTrig.J158N7.Cos.out CRALP.BulkTrig.J158N8.Cos.out CRALP.BulkTrig.J158N9.Cos.out CRALP.BulkTrig.J158N2.Sin.out CRALP.BulkTrig.J158N3.Sin.out CRALP.BulkTrig.J158N4.Sin.out CRALP.BulkTrig.J158N5.Sin.out CRALP.BulkTrig.J158N7.Sin.out CRALP.BulkTrig.J158N8.Sin.out CRALP.BulkTrig.J158N9.Sin.out) lamBox158
    (esB false 158 (gdiv d158.im (twoV 158)) lamBox158)) (CRALP.NativeFormAttachment.hb046 false 158) :=
  hb_box false cmF158 pmpF158 lam158 esF158 (by decide +kernel)
noncomputable def rsB159 : Grid := gdiv d159.im (twoV 159)
def thB159 : Grid := thBox CRALP.BulkTrig.J159N2.Sin.out CRALP.BulkTrig.J159N3.Sin.out CRALP.BulkTrig.J159N4.Sin.out CRALP.BulkTrig.J159N5.Sin.out CRALP.BulkTrig.J159N7.Sin.out CRALP.BulkTrig.J159N8.Sin.out CRALP.BulkTrig.J159N9.Sin.out
noncomputable def aiB159 : Grid := aiBox true 159 rsB159 thB159
theorem ai159 : Encl aiB159 (CRALP.GammaEntries.AI true 159) := ai_box true rs159 th159
theorem hb159 : Encl (hbBox true 159 (cmBox true 159) (pmpBox true 159 CRALP.BulkTrig.J159N2.Cos.out CRALP.BulkTrig.J159N3.Cos.out CRALP.BulkTrig.J159N4.Cos.out CRALP.BulkTrig.J159N5.Cos.out CRALP.BulkTrig.J159N7.Cos.out CRALP.BulkTrig.J159N8.Cos.out CRALP.BulkTrig.J159N9.Cos.out CRALP.BulkTrig.J159N2.Sin.out CRALP.BulkTrig.J159N3.Sin.out CRALP.BulkTrig.J159N4.Sin.out CRALP.BulkTrig.J159N5.Sin.out CRALP.BulkTrig.J159N7.Sin.out CRALP.BulkTrig.J159N8.Sin.out CRALP.BulkTrig.J159N9.Sin.out) lamBox159
    (esB true 159 (gdiv d159.im (twoV 159)) lamBox159)) (CRALP.NativeFormAttachment.hb046 true 159) :=
  hb_box true cmT159 pmpT159 lam159 esT159 (by decide +kernel)
noncomputable def rsB160 : Grid := gdiv d160.im (twoV 160)
def thB160 : Grid := thBox CRALP.BulkTrig.J160N2.Sin.out CRALP.BulkTrig.J160N3.Sin.out CRALP.BulkTrig.J160N4.Sin.out CRALP.BulkTrig.J160N5.Sin.out CRALP.BulkTrig.J160N7.Sin.out CRALP.BulkTrig.J160N8.Sin.out CRALP.BulkTrig.J160N9.Sin.out
noncomputable def aiB160 : Grid := aiBox false 160 rsB160 thB160
theorem ai160 : Encl aiB160 (CRALP.GammaEntries.AI false 160) := ai_box false rs160 th160
theorem hb160 : Encl (hbBox false 160 (cmBox false 160) (pmpBox false 160 CRALP.BulkTrig.J160N2.Cos.out CRALP.BulkTrig.J160N3.Cos.out CRALP.BulkTrig.J160N4.Cos.out CRALP.BulkTrig.J160N5.Cos.out CRALP.BulkTrig.J160N7.Cos.out CRALP.BulkTrig.J160N8.Cos.out CRALP.BulkTrig.J160N9.Cos.out CRALP.BulkTrig.J160N2.Sin.out CRALP.BulkTrig.J160N3.Sin.out CRALP.BulkTrig.J160N4.Sin.out CRALP.BulkTrig.J160N5.Sin.out CRALP.BulkTrig.J160N7.Sin.out CRALP.BulkTrig.J160N8.Sin.out CRALP.BulkTrig.J160N9.Sin.out) lamBox160
    (esB false 160 (gdiv d160.im (twoV 160)) lamBox160)) (CRALP.NativeFormAttachment.hb046 false 160) :=
  hb_box false cmF160 pmpF160 lam160 esF160 (by decide +kernel)
noncomputable def rsB161 : Grid := gdiv d161.im (twoV 161)
def thB161 : Grid := thBox CRALP.BulkTrig.J161N2.Sin.out CRALP.BulkTrig.J161N3.Sin.out CRALP.BulkTrig.J161N4.Sin.out CRALP.BulkTrig.J161N5.Sin.out CRALP.BulkTrig.J161N7.Sin.out CRALP.BulkTrig.J161N8.Sin.out CRALP.BulkTrig.J161N9.Sin.out
noncomputable def aiB161 : Grid := aiBox true 161 rsB161 thB161
theorem ai161 : Encl aiB161 (CRALP.GammaEntries.AI true 161) := ai_box true rs161 th161
theorem hb161 : Encl (hbBox true 161 (cmBox true 161) (pmpBox true 161 CRALP.BulkTrig.J161N2.Cos.out CRALP.BulkTrig.J161N3.Cos.out CRALP.BulkTrig.J161N4.Cos.out CRALP.BulkTrig.J161N5.Cos.out CRALP.BulkTrig.J161N7.Cos.out CRALP.BulkTrig.J161N8.Cos.out CRALP.BulkTrig.J161N9.Cos.out CRALP.BulkTrig.J161N2.Sin.out CRALP.BulkTrig.J161N3.Sin.out CRALP.BulkTrig.J161N4.Sin.out CRALP.BulkTrig.J161N5.Sin.out CRALP.BulkTrig.J161N7.Sin.out CRALP.BulkTrig.J161N8.Sin.out CRALP.BulkTrig.J161N9.Sin.out) lamBox161
    (esB true 161 (gdiv d161.im (twoV 161)) lamBox161)) (CRALP.NativeFormAttachment.hb046 true 161) :=
  hb_box true cmT161 pmpT161 lam161 esT161 (by decide +kernel)
noncomputable def rsB162 : Grid := gdiv d162.im (twoV 162)
def thB162 : Grid := thBox CRALP.BulkTrig.J162N2.Sin.out CRALP.BulkTrig.J162N3.Sin.out CRALP.BulkTrig.J162N4.Sin.out CRALP.BulkTrig.J162N5.Sin.out CRALP.BulkTrig.J162N7.Sin.out CRALP.BulkTrig.J162N8.Sin.out CRALP.BulkTrig.J162N9.Sin.out
noncomputable def aiB162 : Grid := aiBox false 162 rsB162 thB162
theorem ai162 : Encl aiB162 (CRALP.GammaEntries.AI false 162) := ai_box false rs162 th162
theorem hb162 : Encl (hbBox false 162 (cmBox false 162) (pmpBox false 162 CRALP.BulkTrig.J162N2.Cos.out CRALP.BulkTrig.J162N3.Cos.out CRALP.BulkTrig.J162N4.Cos.out CRALP.BulkTrig.J162N5.Cos.out CRALP.BulkTrig.J162N7.Cos.out CRALP.BulkTrig.J162N8.Cos.out CRALP.BulkTrig.J162N9.Cos.out CRALP.BulkTrig.J162N2.Sin.out CRALP.BulkTrig.J162N3.Sin.out CRALP.BulkTrig.J162N4.Sin.out CRALP.BulkTrig.J162N5.Sin.out CRALP.BulkTrig.J162N7.Sin.out CRALP.BulkTrig.J162N8.Sin.out CRALP.BulkTrig.J162N9.Sin.out) lamBox162
    (esB false 162 (gdiv d162.im (twoV 162)) lamBox162)) (CRALP.NativeFormAttachment.hb046 false 162) :=
  hb_box false cmF162 pmpF162 lam162 esF162 (by decide +kernel)
noncomputable def rsB163 : Grid := gdiv d163.im (twoV 163)
def thB163 : Grid := thBox CRALP.BulkTrig.J163N2.Sin.out CRALP.BulkTrig.J163N3.Sin.out CRALP.BulkTrig.J163N4.Sin.out CRALP.BulkTrig.J163N5.Sin.out CRALP.BulkTrig.J163N7.Sin.out CRALP.BulkTrig.J163N8.Sin.out CRALP.BulkTrig.J163N9.Sin.out
noncomputable def aiB163 : Grid := aiBox true 163 rsB163 thB163
theorem ai163 : Encl aiB163 (CRALP.GammaEntries.AI true 163) := ai_box true rs163 th163
theorem hb163 : Encl (hbBox true 163 (cmBox true 163) (pmpBox true 163 CRALP.BulkTrig.J163N2.Cos.out CRALP.BulkTrig.J163N3.Cos.out CRALP.BulkTrig.J163N4.Cos.out CRALP.BulkTrig.J163N5.Cos.out CRALP.BulkTrig.J163N7.Cos.out CRALP.BulkTrig.J163N8.Cos.out CRALP.BulkTrig.J163N9.Cos.out CRALP.BulkTrig.J163N2.Sin.out CRALP.BulkTrig.J163N3.Sin.out CRALP.BulkTrig.J163N4.Sin.out CRALP.BulkTrig.J163N5.Sin.out CRALP.BulkTrig.J163N7.Sin.out CRALP.BulkTrig.J163N8.Sin.out CRALP.BulkTrig.J163N9.Sin.out) lamBox163
    (esB true 163 (gdiv d163.im (twoV 163)) lamBox163)) (CRALP.NativeFormAttachment.hb046 true 163) :=
  hb_box true cmT163 pmpT163 lam163 esT163 (by decide +kernel)
noncomputable def rsB164 : Grid := gdiv d164.im (twoV 164)
def thB164 : Grid := thBox CRALP.BulkTrig.J164N2.Sin.out CRALP.BulkTrig.J164N3.Sin.out CRALP.BulkTrig.J164N4.Sin.out CRALP.BulkTrig.J164N5.Sin.out CRALP.BulkTrig.J164N7.Sin.out CRALP.BulkTrig.J164N8.Sin.out CRALP.BulkTrig.J164N9.Sin.out
noncomputable def aiB164 : Grid := aiBox false 164 rsB164 thB164
theorem ai164 : Encl aiB164 (CRALP.GammaEntries.AI false 164) := ai_box false rs164 th164
theorem hb164 : Encl (hbBox false 164 (cmBox false 164) (pmpBox false 164 CRALP.BulkTrig.J164N2.Cos.out CRALP.BulkTrig.J164N3.Cos.out CRALP.BulkTrig.J164N4.Cos.out CRALP.BulkTrig.J164N5.Cos.out CRALP.BulkTrig.J164N7.Cos.out CRALP.BulkTrig.J164N8.Cos.out CRALP.BulkTrig.J164N9.Cos.out CRALP.BulkTrig.J164N2.Sin.out CRALP.BulkTrig.J164N3.Sin.out CRALP.BulkTrig.J164N4.Sin.out CRALP.BulkTrig.J164N5.Sin.out CRALP.BulkTrig.J164N7.Sin.out CRALP.BulkTrig.J164N8.Sin.out CRALP.BulkTrig.J164N9.Sin.out) lamBox164
    (esB false 164 (gdiv d164.im (twoV 164)) lamBox164)) (CRALP.NativeFormAttachment.hb046 false 164) :=
  hb_box false cmF164 pmpF164 lam164 esF164 (by decide +kernel)
noncomputable def rsB165 : Grid := gdiv d165.im (twoV 165)
def thB165 : Grid := thBox CRALP.BulkTrig.J165N2.Sin.out CRALP.BulkTrig.J165N3.Sin.out CRALP.BulkTrig.J165N4.Sin.out CRALP.BulkTrig.J165N5.Sin.out CRALP.BulkTrig.J165N7.Sin.out CRALP.BulkTrig.J165N8.Sin.out CRALP.BulkTrig.J165N9.Sin.out
noncomputable def aiB165 : Grid := aiBox true 165 rsB165 thB165
theorem ai165 : Encl aiB165 (CRALP.GammaEntries.AI true 165) := ai_box true rs165 th165
theorem hb165 : Encl (hbBox true 165 (cmBox true 165) (pmpBox true 165 CRALP.BulkTrig.J165N2.Cos.out CRALP.BulkTrig.J165N3.Cos.out CRALP.BulkTrig.J165N4.Cos.out CRALP.BulkTrig.J165N5.Cos.out CRALP.BulkTrig.J165N7.Cos.out CRALP.BulkTrig.J165N8.Cos.out CRALP.BulkTrig.J165N9.Cos.out CRALP.BulkTrig.J165N2.Sin.out CRALP.BulkTrig.J165N3.Sin.out CRALP.BulkTrig.J165N4.Sin.out CRALP.BulkTrig.J165N5.Sin.out CRALP.BulkTrig.J165N7.Sin.out CRALP.BulkTrig.J165N8.Sin.out CRALP.BulkTrig.J165N9.Sin.out) lamBox165
    (esB true 165 (gdiv d165.im (twoV 165)) lamBox165)) (CRALP.NativeFormAttachment.hb046 true 165) :=
  hb_box true cmT165 pmpT165 lam165 esT165 (by decide +kernel)
noncomputable def rsB166 : Grid := gdiv d166.im (twoV 166)
def thB166 : Grid := thBox CRALP.BulkTrig.J166N2.Sin.out CRALP.BulkTrig.J166N3.Sin.out CRALP.BulkTrig.J166N4.Sin.out CRALP.BulkTrig.J166N5.Sin.out CRALP.BulkTrig.J166N7.Sin.out CRALP.BulkTrig.J166N8.Sin.out CRALP.BulkTrig.J166N9.Sin.out
noncomputable def aiB166 : Grid := aiBox false 166 rsB166 thB166
theorem ai166 : Encl aiB166 (CRALP.GammaEntries.AI false 166) := ai_box false rs166 th166
theorem hb166 : Encl (hbBox false 166 (cmBox false 166) (pmpBox false 166 CRALP.BulkTrig.J166N2.Cos.out CRALP.BulkTrig.J166N3.Cos.out CRALP.BulkTrig.J166N4.Cos.out CRALP.BulkTrig.J166N5.Cos.out CRALP.BulkTrig.J166N7.Cos.out CRALP.BulkTrig.J166N8.Cos.out CRALP.BulkTrig.J166N9.Cos.out CRALP.BulkTrig.J166N2.Sin.out CRALP.BulkTrig.J166N3.Sin.out CRALP.BulkTrig.J166N4.Sin.out CRALP.BulkTrig.J166N5.Sin.out CRALP.BulkTrig.J166N7.Sin.out CRALP.BulkTrig.J166N8.Sin.out CRALP.BulkTrig.J166N9.Sin.out) lamBox166
    (esB false 166 (gdiv d166.im (twoV 166)) lamBox166)) (CRALP.NativeFormAttachment.hb046 false 166) :=
  hb_box false cmF166 pmpF166 lam166 esF166 (by decide +kernel)
noncomputable def rsB167 : Grid := gdiv d167.im (twoV 167)
def thB167 : Grid := thBox CRALP.BulkTrig.J167N2.Sin.out CRALP.BulkTrig.J167N3.Sin.out CRALP.BulkTrig.J167N4.Sin.out CRALP.BulkTrig.J167N5.Sin.out CRALP.BulkTrig.J167N7.Sin.out CRALP.BulkTrig.J167N8.Sin.out CRALP.BulkTrig.J167N9.Sin.out
noncomputable def aiB167 : Grid := aiBox true 167 rsB167 thB167
theorem ai167 : Encl aiB167 (CRALP.GammaEntries.AI true 167) := ai_box true rs167 th167
theorem hb167 : Encl (hbBox true 167 (cmBox true 167) (pmpBox true 167 CRALP.BulkTrig.J167N2.Cos.out CRALP.BulkTrig.J167N3.Cos.out CRALP.BulkTrig.J167N4.Cos.out CRALP.BulkTrig.J167N5.Cos.out CRALP.BulkTrig.J167N7.Cos.out CRALP.BulkTrig.J167N8.Cos.out CRALP.BulkTrig.J167N9.Cos.out CRALP.BulkTrig.J167N2.Sin.out CRALP.BulkTrig.J167N3.Sin.out CRALP.BulkTrig.J167N4.Sin.out CRALP.BulkTrig.J167N5.Sin.out CRALP.BulkTrig.J167N7.Sin.out CRALP.BulkTrig.J167N8.Sin.out CRALP.BulkTrig.J167N9.Sin.out) lamBox167
    (esB true 167 (gdiv d167.im (twoV 167)) lamBox167)) (CRALP.NativeFormAttachment.hb046 true 167) :=
  hb_box true cmT167 pmpT167 lam167 esT167 (by decide +kernel)
noncomputable def rsB168 : Grid := gdiv d168.im (twoV 168)
def thB168 : Grid := thBox CRALP.BulkTrig.J168N2.Sin.out CRALP.BulkTrig.J168N3.Sin.out CRALP.BulkTrig.J168N4.Sin.out CRALP.BulkTrig.J168N5.Sin.out CRALP.BulkTrig.J168N7.Sin.out CRALP.BulkTrig.J168N8.Sin.out CRALP.BulkTrig.J168N9.Sin.out
noncomputable def aiB168 : Grid := aiBox false 168 rsB168 thB168
theorem ai168 : Encl aiB168 (CRALP.GammaEntries.AI false 168) := ai_box false rs168 th168
theorem hb168 : Encl (hbBox false 168 (cmBox false 168) (pmpBox false 168 CRALP.BulkTrig.J168N2.Cos.out CRALP.BulkTrig.J168N3.Cos.out CRALP.BulkTrig.J168N4.Cos.out CRALP.BulkTrig.J168N5.Cos.out CRALP.BulkTrig.J168N7.Cos.out CRALP.BulkTrig.J168N8.Cos.out CRALP.BulkTrig.J168N9.Cos.out CRALP.BulkTrig.J168N2.Sin.out CRALP.BulkTrig.J168N3.Sin.out CRALP.BulkTrig.J168N4.Sin.out CRALP.BulkTrig.J168N5.Sin.out CRALP.BulkTrig.J168N7.Sin.out CRALP.BulkTrig.J168N8.Sin.out CRALP.BulkTrig.J168N9.Sin.out) lamBox168
    (esB false 168 (gdiv d168.im (twoV 168)) lamBox168)) (CRALP.NativeFormAttachment.hb046 false 168) :=
  hb_box false cmF168 pmpF168 lam168 esF168 (by decide +kernel)
noncomputable def rsB169 : Grid := gdiv d169.im (twoV 169)
def thB169 : Grid := thBox CRALP.BulkTrig.J169N2.Sin.out CRALP.BulkTrig.J169N3.Sin.out CRALP.BulkTrig.J169N4.Sin.out CRALP.BulkTrig.J169N5.Sin.out CRALP.BulkTrig.J169N7.Sin.out CRALP.BulkTrig.J169N8.Sin.out CRALP.BulkTrig.J169N9.Sin.out
noncomputable def aiB169 : Grid := aiBox true 169 rsB169 thB169
theorem ai169 : Encl aiB169 (CRALP.GammaEntries.AI true 169) := ai_box true rs169 th169
theorem hb169 : Encl (hbBox true 169 (cmBox true 169) (pmpBox true 169 CRALP.BulkTrig.J169N2.Cos.out CRALP.BulkTrig.J169N3.Cos.out CRALP.BulkTrig.J169N4.Cos.out CRALP.BulkTrig.J169N5.Cos.out CRALP.BulkTrig.J169N7.Cos.out CRALP.BulkTrig.J169N8.Cos.out CRALP.BulkTrig.J169N9.Cos.out CRALP.BulkTrig.J169N2.Sin.out CRALP.BulkTrig.J169N3.Sin.out CRALP.BulkTrig.J169N4.Sin.out CRALP.BulkTrig.J169N5.Sin.out CRALP.BulkTrig.J169N7.Sin.out CRALP.BulkTrig.J169N8.Sin.out CRALP.BulkTrig.J169N9.Sin.out) lamBox169
    (esB true 169 (gdiv d169.im (twoV 169)) lamBox169)) (CRALP.NativeFormAttachment.hb046 true 169) :=
  hb_box true cmT169 pmpT169 lam169 esT169 (by decide +kernel)
noncomputable def rsB170 : Grid := gdiv d170.im (twoV 170)
def thB170 : Grid := thBox CRALP.BulkTrig.J170N2.Sin.out CRALP.BulkTrig.J170N3.Sin.out CRALP.BulkTrig.J170N4.Sin.out CRALP.BulkTrig.J170N5.Sin.out CRALP.BulkTrig.J170N7.Sin.out CRALP.BulkTrig.J170N8.Sin.out CRALP.BulkTrig.J170N9.Sin.out
noncomputable def aiB170 : Grid := aiBox false 170 rsB170 thB170
theorem ai170 : Encl aiB170 (CRALP.GammaEntries.AI false 170) := ai_box false rs170 th170
theorem hb170 : Encl (hbBox false 170 (cmBox false 170) (pmpBox false 170 CRALP.BulkTrig.J170N2.Cos.out CRALP.BulkTrig.J170N3.Cos.out CRALP.BulkTrig.J170N4.Cos.out CRALP.BulkTrig.J170N5.Cos.out CRALP.BulkTrig.J170N7.Cos.out CRALP.BulkTrig.J170N8.Cos.out CRALP.BulkTrig.J170N9.Cos.out CRALP.BulkTrig.J170N2.Sin.out CRALP.BulkTrig.J170N3.Sin.out CRALP.BulkTrig.J170N4.Sin.out CRALP.BulkTrig.J170N5.Sin.out CRALP.BulkTrig.J170N7.Sin.out CRALP.BulkTrig.J170N8.Sin.out CRALP.BulkTrig.J170N9.Sin.out) lamBox170
    (esB false 170 (gdiv d170.im (twoV 170)) lamBox170)) (CRALP.NativeFormAttachment.hb046 false 170) :=
  hb_box false cmF170 pmpF170 lam170 esF170 (by decide +kernel)
noncomputable def rsB171 : Grid := gdiv d171.im (twoV 171)
def thB171 : Grid := thBox CRALP.BulkTrig.J171N2.Sin.out CRALP.BulkTrig.J171N3.Sin.out CRALP.BulkTrig.J171N4.Sin.out CRALP.BulkTrig.J171N5.Sin.out CRALP.BulkTrig.J171N7.Sin.out CRALP.BulkTrig.J171N8.Sin.out CRALP.BulkTrig.J171N9.Sin.out
noncomputable def aiB171 : Grid := aiBox true 171 rsB171 thB171
theorem ai171 : Encl aiB171 (CRALP.GammaEntries.AI true 171) := ai_box true rs171 th171
theorem hb171 : Encl (hbBox true 171 (cmBox true 171) (pmpBox true 171 CRALP.BulkTrig.J171N2.Cos.out CRALP.BulkTrig.J171N3.Cos.out CRALP.BulkTrig.J171N4.Cos.out CRALP.BulkTrig.J171N5.Cos.out CRALP.BulkTrig.J171N7.Cos.out CRALP.BulkTrig.J171N8.Cos.out CRALP.BulkTrig.J171N9.Cos.out CRALP.BulkTrig.J171N2.Sin.out CRALP.BulkTrig.J171N3.Sin.out CRALP.BulkTrig.J171N4.Sin.out CRALP.BulkTrig.J171N5.Sin.out CRALP.BulkTrig.J171N7.Sin.out CRALP.BulkTrig.J171N8.Sin.out CRALP.BulkTrig.J171N9.Sin.out) lamBox171
    (esB true 171 (gdiv d171.im (twoV 171)) lamBox171)) (CRALP.NativeFormAttachment.hb046 true 171) :=
  hb_box true cmT171 pmpT171 lam171 esT171 (by decide +kernel)
noncomputable def rsB172 : Grid := gdiv d172.im (twoV 172)
def thB172 : Grid := thBox CRALP.BulkTrig.J172N2.Sin.out CRALP.BulkTrig.J172N3.Sin.out CRALP.BulkTrig.J172N4.Sin.out CRALP.BulkTrig.J172N5.Sin.out CRALP.BulkTrig.J172N7.Sin.out CRALP.BulkTrig.J172N8.Sin.out CRALP.BulkTrig.J172N9.Sin.out
noncomputable def aiB172 : Grid := aiBox false 172 rsB172 thB172
theorem ai172 : Encl aiB172 (CRALP.GammaEntries.AI false 172) := ai_box false rs172 th172
theorem hb172 : Encl (hbBox false 172 (cmBox false 172) (pmpBox false 172 CRALP.BulkTrig.J172N2.Cos.out CRALP.BulkTrig.J172N3.Cos.out CRALP.BulkTrig.J172N4.Cos.out CRALP.BulkTrig.J172N5.Cos.out CRALP.BulkTrig.J172N7.Cos.out CRALP.BulkTrig.J172N8.Cos.out CRALP.BulkTrig.J172N9.Cos.out CRALP.BulkTrig.J172N2.Sin.out CRALP.BulkTrig.J172N3.Sin.out CRALP.BulkTrig.J172N4.Sin.out CRALP.BulkTrig.J172N5.Sin.out CRALP.BulkTrig.J172N7.Sin.out CRALP.BulkTrig.J172N8.Sin.out CRALP.BulkTrig.J172N9.Sin.out) lamBox172
    (esB false 172 (gdiv d172.im (twoV 172)) lamBox172)) (CRALP.NativeFormAttachment.hb046 false 172) :=
  hb_box false cmF172 pmpF172 lam172 esF172 (by decide +kernel)
noncomputable def rsB173 : Grid := gdiv d173.im (twoV 173)
def thB173 : Grid := thBox CRALP.BulkTrig.J173N2.Sin.out CRALP.BulkTrig.J173N3.Sin.out CRALP.BulkTrig.J173N4.Sin.out CRALP.BulkTrig.J173N5.Sin.out CRALP.BulkTrig.J173N7.Sin.out CRALP.BulkTrig.J173N8.Sin.out CRALP.BulkTrig.J173N9.Sin.out
noncomputable def aiB173 : Grid := aiBox true 173 rsB173 thB173
theorem ai173 : Encl aiB173 (CRALP.GammaEntries.AI true 173) := ai_box true rs173 th173
theorem hb173 : Encl (hbBox true 173 (cmBox true 173) (pmpBox true 173 CRALP.BulkTrig.J173N2.Cos.out CRALP.BulkTrig.J173N3.Cos.out CRALP.BulkTrig.J173N4.Cos.out CRALP.BulkTrig.J173N5.Cos.out CRALP.BulkTrig.J173N7.Cos.out CRALP.BulkTrig.J173N8.Cos.out CRALP.BulkTrig.J173N9.Cos.out CRALP.BulkTrig.J173N2.Sin.out CRALP.BulkTrig.J173N3.Sin.out CRALP.BulkTrig.J173N4.Sin.out CRALP.BulkTrig.J173N5.Sin.out CRALP.BulkTrig.J173N7.Sin.out CRALP.BulkTrig.J173N8.Sin.out CRALP.BulkTrig.J173N9.Sin.out) lamBox173
    (esB true 173 (gdiv d173.im (twoV 173)) lamBox173)) (CRALP.NativeFormAttachment.hb046 true 173) :=
  hb_box true cmT173 pmpT173 lam173 esT173 (by decide +kernel)
noncomputable def rsB174 : Grid := gdiv d174.im (twoV 174)
def thB174 : Grid := thBox CRALP.BulkTrig.J174N2.Sin.out CRALP.BulkTrig.J174N3.Sin.out CRALP.BulkTrig.J174N4.Sin.out CRALP.BulkTrig.J174N5.Sin.out CRALP.BulkTrig.J174N7.Sin.out CRALP.BulkTrig.J174N8.Sin.out CRALP.BulkTrig.J174N9.Sin.out
noncomputable def aiB174 : Grid := aiBox false 174 rsB174 thB174
theorem ai174 : Encl aiB174 (CRALP.GammaEntries.AI false 174) := ai_box false rs174 th174
theorem hb174 : Encl (hbBox false 174 (cmBox false 174) (pmpBox false 174 CRALP.BulkTrig.J174N2.Cos.out CRALP.BulkTrig.J174N3.Cos.out CRALP.BulkTrig.J174N4.Cos.out CRALP.BulkTrig.J174N5.Cos.out CRALP.BulkTrig.J174N7.Cos.out CRALP.BulkTrig.J174N8.Cos.out CRALP.BulkTrig.J174N9.Cos.out CRALP.BulkTrig.J174N2.Sin.out CRALP.BulkTrig.J174N3.Sin.out CRALP.BulkTrig.J174N4.Sin.out CRALP.BulkTrig.J174N5.Sin.out CRALP.BulkTrig.J174N7.Sin.out CRALP.BulkTrig.J174N8.Sin.out CRALP.BulkTrig.J174N9.Sin.out) lamBox174
    (esB false 174 (gdiv d174.im (twoV 174)) lamBox174)) (CRALP.NativeFormAttachment.hb046 false 174) :=
  hb_box false cmF174 pmpF174 lam174 esF174 (by decide +kernel)
noncomputable def rsB175 : Grid := gdiv d175.im (twoV 175)
def thB175 : Grid := thBox CRALP.BulkTrig.J175N2.Sin.out CRALP.BulkTrig.J175N3.Sin.out CRALP.BulkTrig.J175N4.Sin.out CRALP.BulkTrig.J175N5.Sin.out CRALP.BulkTrig.J175N7.Sin.out CRALP.BulkTrig.J175N8.Sin.out CRALP.BulkTrig.J175N9.Sin.out
noncomputable def aiB175 : Grid := aiBox true 175 rsB175 thB175
theorem ai175 : Encl aiB175 (CRALP.GammaEntries.AI true 175) := ai_box true rs175 th175
theorem hb175 : Encl (hbBox true 175 (cmBox true 175) (pmpBox true 175 CRALP.BulkTrig.J175N2.Cos.out CRALP.BulkTrig.J175N3.Cos.out CRALP.BulkTrig.J175N4.Cos.out CRALP.BulkTrig.J175N5.Cos.out CRALP.BulkTrig.J175N7.Cos.out CRALP.BulkTrig.J175N8.Cos.out CRALP.BulkTrig.J175N9.Cos.out CRALP.BulkTrig.J175N2.Sin.out CRALP.BulkTrig.J175N3.Sin.out CRALP.BulkTrig.J175N4.Sin.out CRALP.BulkTrig.J175N5.Sin.out CRALP.BulkTrig.J175N7.Sin.out CRALP.BulkTrig.J175N8.Sin.out CRALP.BulkTrig.J175N9.Sin.out) lamBox175
    (esB true 175 (gdiv d175.im (twoV 175)) lamBox175)) (CRALP.NativeFormAttachment.hb046 true 175) :=
  hb_box true cmT175 pmpT175 lam175 esT175 (by decide +kernel)
noncomputable def rsB176 : Grid := gdiv d176.im (twoV 176)
def thB176 : Grid := thBox CRALP.BulkTrig.J176N2.Sin.out CRALP.BulkTrig.J176N3.Sin.out CRALP.BulkTrig.J176N4.Sin.out CRALP.BulkTrig.J176N5.Sin.out CRALP.BulkTrig.J176N7.Sin.out CRALP.BulkTrig.J176N8.Sin.out CRALP.BulkTrig.J176N9.Sin.out
noncomputable def aiB176 : Grid := aiBox false 176 rsB176 thB176
theorem ai176 : Encl aiB176 (CRALP.GammaEntries.AI false 176) := ai_box false rs176 th176
theorem hb176 : Encl (hbBox false 176 (cmBox false 176) (pmpBox false 176 CRALP.BulkTrig.J176N2.Cos.out CRALP.BulkTrig.J176N3.Cos.out CRALP.BulkTrig.J176N4.Cos.out CRALP.BulkTrig.J176N5.Cos.out CRALP.BulkTrig.J176N7.Cos.out CRALP.BulkTrig.J176N8.Cos.out CRALP.BulkTrig.J176N9.Cos.out CRALP.BulkTrig.J176N2.Sin.out CRALP.BulkTrig.J176N3.Sin.out CRALP.BulkTrig.J176N4.Sin.out CRALP.BulkTrig.J176N5.Sin.out CRALP.BulkTrig.J176N7.Sin.out CRALP.BulkTrig.J176N8.Sin.out CRALP.BulkTrig.J176N9.Sin.out) lamBox176
    (esB false 176 (gdiv d176.im (twoV 176)) lamBox176)) (CRALP.NativeFormAttachment.hb046 false 176) :=
  hb_box false cmF176 pmpF176 lam176 esF176 (by decide +kernel)
noncomputable def rsB177 : Grid := gdiv d177.im (twoV 177)
def thB177 : Grid := thBox CRALP.BulkTrig.J177N2.Sin.out CRALP.BulkTrig.J177N3.Sin.out CRALP.BulkTrig.J177N4.Sin.out CRALP.BulkTrig.J177N5.Sin.out CRALP.BulkTrig.J177N7.Sin.out CRALP.BulkTrig.J177N8.Sin.out CRALP.BulkTrig.J177N9.Sin.out
noncomputable def aiB177 : Grid := aiBox true 177 rsB177 thB177
theorem ai177 : Encl aiB177 (CRALP.GammaEntries.AI true 177) := ai_box true rs177 th177
theorem hb177 : Encl (hbBox true 177 (cmBox true 177) (pmpBox true 177 CRALP.BulkTrig.J177N2.Cos.out CRALP.BulkTrig.J177N3.Cos.out CRALP.BulkTrig.J177N4.Cos.out CRALP.BulkTrig.J177N5.Cos.out CRALP.BulkTrig.J177N7.Cos.out CRALP.BulkTrig.J177N8.Cos.out CRALP.BulkTrig.J177N9.Cos.out CRALP.BulkTrig.J177N2.Sin.out CRALP.BulkTrig.J177N3.Sin.out CRALP.BulkTrig.J177N4.Sin.out CRALP.BulkTrig.J177N5.Sin.out CRALP.BulkTrig.J177N7.Sin.out CRALP.BulkTrig.J177N8.Sin.out CRALP.BulkTrig.J177N9.Sin.out) lamBox177
    (esB true 177 (gdiv d177.im (twoV 177)) lamBox177)) (CRALP.NativeFormAttachment.hb046 true 177) :=
  hb_box true cmT177 pmpT177 lam177 esT177 (by decide +kernel)
noncomputable def rsB178 : Grid := gdiv d178.im (twoV 178)
def thB178 : Grid := thBox CRALP.BulkTrig.J178N2.Sin.out CRALP.BulkTrig.J178N3.Sin.out CRALP.BulkTrig.J178N4.Sin.out CRALP.BulkTrig.J178N5.Sin.out CRALP.BulkTrig.J178N7.Sin.out CRALP.BulkTrig.J178N8.Sin.out CRALP.BulkTrig.J178N9.Sin.out
noncomputable def aiB178 : Grid := aiBox false 178 rsB178 thB178
theorem ai178 : Encl aiB178 (CRALP.GammaEntries.AI false 178) := ai_box false rs178 th178
theorem hb178 : Encl (hbBox false 178 (cmBox false 178) (pmpBox false 178 CRALP.BulkTrig.J178N2.Cos.out CRALP.BulkTrig.J178N3.Cos.out CRALP.BulkTrig.J178N4.Cos.out CRALP.BulkTrig.J178N5.Cos.out CRALP.BulkTrig.J178N7.Cos.out CRALP.BulkTrig.J178N8.Cos.out CRALP.BulkTrig.J178N9.Cos.out CRALP.BulkTrig.J178N2.Sin.out CRALP.BulkTrig.J178N3.Sin.out CRALP.BulkTrig.J178N4.Sin.out CRALP.BulkTrig.J178N5.Sin.out CRALP.BulkTrig.J178N7.Sin.out CRALP.BulkTrig.J178N8.Sin.out CRALP.BulkTrig.J178N9.Sin.out) lamBox178
    (esB false 178 (gdiv d178.im (twoV 178)) lamBox178)) (CRALP.NativeFormAttachment.hb046 false 178) :=
  hb_box false cmF178 pmpF178 lam178 esF178 (by decide +kernel)
noncomputable def rsB179 : Grid := gdiv d179.im (twoV 179)
def thB179 : Grid := thBox CRALP.BulkTrig.J179N2.Sin.out CRALP.BulkTrig.J179N3.Sin.out CRALP.BulkTrig.J179N4.Sin.out CRALP.BulkTrig.J179N5.Sin.out CRALP.BulkTrig.J179N7.Sin.out CRALP.BulkTrig.J179N8.Sin.out CRALP.BulkTrig.J179N9.Sin.out
noncomputable def aiB179 : Grid := aiBox true 179 rsB179 thB179
theorem ai179 : Encl aiB179 (CRALP.GammaEntries.AI true 179) := ai_box true rs179 th179
theorem hb179 : Encl (hbBox true 179 (cmBox true 179) (pmpBox true 179 CRALP.BulkTrig.J179N2.Cos.out CRALP.BulkTrig.J179N3.Cos.out CRALP.BulkTrig.J179N4.Cos.out CRALP.BulkTrig.J179N5.Cos.out CRALP.BulkTrig.J179N7.Cos.out CRALP.BulkTrig.J179N8.Cos.out CRALP.BulkTrig.J179N9.Cos.out CRALP.BulkTrig.J179N2.Sin.out CRALP.BulkTrig.J179N3.Sin.out CRALP.BulkTrig.J179N4.Sin.out CRALP.BulkTrig.J179N5.Sin.out CRALP.BulkTrig.J179N7.Sin.out CRALP.BulkTrig.J179N8.Sin.out CRALP.BulkTrig.J179N9.Sin.out) lamBox179
    (esB true 179 (gdiv d179.im (twoV 179)) lamBox179)) (CRALP.NativeFormAttachment.hb046 true 179) :=
  hb_box true cmT179 pmpT179 lam179 esT179 (by decide +kernel)
noncomputable def rsB180 : Grid := gdiv d180.im (twoV 180)
def thB180 : Grid := thBox CRALP.BulkTrig.J180N2.Sin.out CRALP.BulkTrig.J180N3.Sin.out CRALP.BulkTrig.J180N4.Sin.out CRALP.BulkTrig.J180N5.Sin.out CRALP.BulkTrig.J180N7.Sin.out CRALP.BulkTrig.J180N8.Sin.out CRALP.BulkTrig.J180N9.Sin.out
noncomputable def aiB180 : Grid := aiBox false 180 rsB180 thB180
theorem ai180 : Encl aiB180 (CRALP.GammaEntries.AI false 180) := ai_box false rs180 th180
theorem hb180 : Encl (hbBox false 180 (cmBox false 180) (pmpBox false 180 CRALP.BulkTrig.J180N2.Cos.out CRALP.BulkTrig.J180N3.Cos.out CRALP.BulkTrig.J180N4.Cos.out CRALP.BulkTrig.J180N5.Cos.out CRALP.BulkTrig.J180N7.Cos.out CRALP.BulkTrig.J180N8.Cos.out CRALP.BulkTrig.J180N9.Cos.out CRALP.BulkTrig.J180N2.Sin.out CRALP.BulkTrig.J180N3.Sin.out CRALP.BulkTrig.J180N4.Sin.out CRALP.BulkTrig.J180N5.Sin.out CRALP.BulkTrig.J180N7.Sin.out CRALP.BulkTrig.J180N8.Sin.out CRALP.BulkTrig.J180N9.Sin.out) lamBox180
    (esB false 180 (gdiv d180.im (twoV 180)) lamBox180)) (CRALP.NativeFormAttachment.hb046 false 180) :=
  hb_box false cmF180 pmpF180 lam180 esF180 (by decide +kernel)
noncomputable def rsB181 : Grid := gdiv d181.im (twoV 181)
def thB181 : Grid := thBox CRALP.BulkTrig.J181N2.Sin.out CRALP.BulkTrig.J181N3.Sin.out CRALP.BulkTrig.J181N4.Sin.out CRALP.BulkTrig.J181N5.Sin.out CRALP.BulkTrig.J181N7.Sin.out CRALP.BulkTrig.J181N8.Sin.out CRALP.BulkTrig.J181N9.Sin.out
noncomputable def aiB181 : Grid := aiBox true 181 rsB181 thB181
theorem ai181 : Encl aiB181 (CRALP.GammaEntries.AI true 181) := ai_box true rs181 th181
theorem hb181 : Encl (hbBox true 181 (cmBox true 181) (pmpBox true 181 CRALP.BulkTrig.J181N2.Cos.out CRALP.BulkTrig.J181N3.Cos.out CRALP.BulkTrig.J181N4.Cos.out CRALP.BulkTrig.J181N5.Cos.out CRALP.BulkTrig.J181N7.Cos.out CRALP.BulkTrig.J181N8.Cos.out CRALP.BulkTrig.J181N9.Cos.out CRALP.BulkTrig.J181N2.Sin.out CRALP.BulkTrig.J181N3.Sin.out CRALP.BulkTrig.J181N4.Sin.out CRALP.BulkTrig.J181N5.Sin.out CRALP.BulkTrig.J181N7.Sin.out CRALP.BulkTrig.J181N8.Sin.out CRALP.BulkTrig.J181N9.Sin.out) lamBox181
    (esB true 181 (gdiv d181.im (twoV 181)) lamBox181)) (CRALP.NativeFormAttachment.hb046 true 181) :=
  hb_box true cmT181 pmpT181 lam181 esT181 (by decide +kernel)
noncomputable def rsB182 : Grid := gdiv d182.im (twoV 182)
def thB182 : Grid := thBox CRALP.BulkTrig.J182N2.Sin.out CRALP.BulkTrig.J182N3.Sin.out CRALP.BulkTrig.J182N4.Sin.out CRALP.BulkTrig.J182N5.Sin.out CRALP.BulkTrig.J182N7.Sin.out CRALP.BulkTrig.J182N8.Sin.out CRALP.BulkTrig.J182N9.Sin.out
noncomputable def aiB182 : Grid := aiBox false 182 rsB182 thB182
theorem ai182 : Encl aiB182 (CRALP.GammaEntries.AI false 182) := ai_box false rs182 th182
theorem hb182 : Encl (hbBox false 182 (cmBox false 182) (pmpBox false 182 CRALP.BulkTrig.J182N2.Cos.out CRALP.BulkTrig.J182N3.Cos.out CRALP.BulkTrig.J182N4.Cos.out CRALP.BulkTrig.J182N5.Cos.out CRALP.BulkTrig.J182N7.Cos.out CRALP.BulkTrig.J182N8.Cos.out CRALP.BulkTrig.J182N9.Cos.out CRALP.BulkTrig.J182N2.Sin.out CRALP.BulkTrig.J182N3.Sin.out CRALP.BulkTrig.J182N4.Sin.out CRALP.BulkTrig.J182N5.Sin.out CRALP.BulkTrig.J182N7.Sin.out CRALP.BulkTrig.J182N8.Sin.out CRALP.BulkTrig.J182N9.Sin.out) lamBox182
    (esB false 182 (gdiv d182.im (twoV 182)) lamBox182)) (CRALP.NativeFormAttachment.hb046 false 182) :=
  hb_box false cmF182 pmpF182 lam182 esF182 (by decide +kernel)
noncomputable def rsB183 : Grid := gdiv d183.im (twoV 183)
def thB183 : Grid := thBox CRALP.BulkTrig.J183N2.Sin.out CRALP.BulkTrig.J183N3.Sin.out CRALP.BulkTrig.J183N4.Sin.out CRALP.BulkTrig.J183N5.Sin.out CRALP.BulkTrig.J183N7.Sin.out CRALP.BulkTrig.J183N8.Sin.out CRALP.BulkTrig.J183N9.Sin.out
noncomputable def aiB183 : Grid := aiBox true 183 rsB183 thB183
theorem ai183 : Encl aiB183 (CRALP.GammaEntries.AI true 183) := ai_box true rs183 th183
theorem hb183 : Encl (hbBox true 183 (cmBox true 183) (pmpBox true 183 CRALP.BulkTrig.J183N2.Cos.out CRALP.BulkTrig.J183N3.Cos.out CRALP.BulkTrig.J183N4.Cos.out CRALP.BulkTrig.J183N5.Cos.out CRALP.BulkTrig.J183N7.Cos.out CRALP.BulkTrig.J183N8.Cos.out CRALP.BulkTrig.J183N9.Cos.out CRALP.BulkTrig.J183N2.Sin.out CRALP.BulkTrig.J183N3.Sin.out CRALP.BulkTrig.J183N4.Sin.out CRALP.BulkTrig.J183N5.Sin.out CRALP.BulkTrig.J183N7.Sin.out CRALP.BulkTrig.J183N8.Sin.out CRALP.BulkTrig.J183N9.Sin.out) lamBox183
    (esB true 183 (gdiv d183.im (twoV 183)) lamBox183)) (CRALP.NativeFormAttachment.hb046 true 183) :=
  hb_box true cmT183 pmpT183 lam183 esT183 (by decide +kernel)
noncomputable def rsB184 : Grid := gdiv d184.im (twoV 184)
def thB184 : Grid := thBox CRALP.BulkTrig.J184N2.Sin.out CRALP.BulkTrig.J184N3.Sin.out CRALP.BulkTrig.J184N4.Sin.out CRALP.BulkTrig.J184N5.Sin.out CRALP.BulkTrig.J184N7.Sin.out CRALP.BulkTrig.J184N8.Sin.out CRALP.BulkTrig.J184N9.Sin.out
noncomputable def aiB184 : Grid := aiBox false 184 rsB184 thB184
theorem ai184 : Encl aiB184 (CRALP.GammaEntries.AI false 184) := ai_box false rs184 th184
theorem hb184 : Encl (hbBox false 184 (cmBox false 184) (pmpBox false 184 CRALP.BulkTrig.J184N2.Cos.out CRALP.BulkTrig.J184N3.Cos.out CRALP.BulkTrig.J184N4.Cos.out CRALP.BulkTrig.J184N5.Cos.out CRALP.BulkTrig.J184N7.Cos.out CRALP.BulkTrig.J184N8.Cos.out CRALP.BulkTrig.J184N9.Cos.out CRALP.BulkTrig.J184N2.Sin.out CRALP.BulkTrig.J184N3.Sin.out CRALP.BulkTrig.J184N4.Sin.out CRALP.BulkTrig.J184N5.Sin.out CRALP.BulkTrig.J184N7.Sin.out CRALP.BulkTrig.J184N8.Sin.out CRALP.BulkTrig.J184N9.Sin.out) lamBox184
    (esB false 184 (gdiv d184.im (twoV 184)) lamBox184)) (CRALP.NativeFormAttachment.hb046 false 184) :=
  hb_box false cmF184 pmpF184 lam184 esF184 (by decide +kernel)
noncomputable def rsB185 : Grid := gdiv d185.im (twoV 185)
def thB185 : Grid := thBox CRALP.BulkTrig.J185N2.Sin.out CRALP.BulkTrig.J185N3.Sin.out CRALP.BulkTrig.J185N4.Sin.out CRALP.BulkTrig.J185N5.Sin.out CRALP.BulkTrig.J185N7.Sin.out CRALP.BulkTrig.J185N8.Sin.out CRALP.BulkTrig.J185N9.Sin.out
noncomputable def aiB185 : Grid := aiBox true 185 rsB185 thB185
theorem ai185 : Encl aiB185 (CRALP.GammaEntries.AI true 185) := ai_box true rs185 th185
theorem hb185 : Encl (hbBox true 185 (cmBox true 185) (pmpBox true 185 CRALP.BulkTrig.J185N2.Cos.out CRALP.BulkTrig.J185N3.Cos.out CRALP.BulkTrig.J185N4.Cos.out CRALP.BulkTrig.J185N5.Cos.out CRALP.BulkTrig.J185N7.Cos.out CRALP.BulkTrig.J185N8.Cos.out CRALP.BulkTrig.J185N9.Cos.out CRALP.BulkTrig.J185N2.Sin.out CRALP.BulkTrig.J185N3.Sin.out CRALP.BulkTrig.J185N4.Sin.out CRALP.BulkTrig.J185N5.Sin.out CRALP.BulkTrig.J185N7.Sin.out CRALP.BulkTrig.J185N8.Sin.out CRALP.BulkTrig.J185N9.Sin.out) lamBox185
    (esB true 185 (gdiv d185.im (twoV 185)) lamBox185)) (CRALP.NativeFormAttachment.hb046 true 185) :=
  hb_box true cmT185 pmpT185 lam185 esT185 (by decide +kernel)
noncomputable def rsB186 : Grid := gdiv d186.im (twoV 186)
def thB186 : Grid := thBox CRALP.BulkTrig.J186N2.Sin.out CRALP.BulkTrig.J186N3.Sin.out CRALP.BulkTrig.J186N4.Sin.out CRALP.BulkTrig.J186N5.Sin.out CRALP.BulkTrig.J186N7.Sin.out CRALP.BulkTrig.J186N8.Sin.out CRALP.BulkTrig.J186N9.Sin.out
noncomputable def aiB186 : Grid := aiBox false 186 rsB186 thB186
theorem ai186 : Encl aiB186 (CRALP.GammaEntries.AI false 186) := ai_box false rs186 th186
theorem hb186 : Encl (hbBox false 186 (cmBox false 186) (pmpBox false 186 CRALP.BulkTrig.J186N2.Cos.out CRALP.BulkTrig.J186N3.Cos.out CRALP.BulkTrig.J186N4.Cos.out CRALP.BulkTrig.J186N5.Cos.out CRALP.BulkTrig.J186N7.Cos.out CRALP.BulkTrig.J186N8.Cos.out CRALP.BulkTrig.J186N9.Cos.out CRALP.BulkTrig.J186N2.Sin.out CRALP.BulkTrig.J186N3.Sin.out CRALP.BulkTrig.J186N4.Sin.out CRALP.BulkTrig.J186N5.Sin.out CRALP.BulkTrig.J186N7.Sin.out CRALP.BulkTrig.J186N8.Sin.out CRALP.BulkTrig.J186N9.Sin.out) lamBox186
    (esB false 186 (gdiv d186.im (twoV 186)) lamBox186)) (CRALP.NativeFormAttachment.hb046 false 186) :=
  hb_box false cmF186 pmpF186 lam186 esF186 (by decide +kernel)
noncomputable def rsB187 : Grid := gdiv d187.im (twoV 187)
def thB187 : Grid := thBox CRALP.BulkTrig.J187N2.Sin.out CRALP.BulkTrig.J187N3.Sin.out CRALP.BulkTrig.J187N4.Sin.out CRALP.BulkTrig.J187N5.Sin.out CRALP.BulkTrig.J187N7.Sin.out CRALP.BulkTrig.J187N8.Sin.out CRALP.BulkTrig.J187N9.Sin.out
noncomputable def aiB187 : Grid := aiBox true 187 rsB187 thB187
theorem ai187 : Encl aiB187 (CRALP.GammaEntries.AI true 187) := ai_box true rs187 th187
theorem hb187 : Encl (hbBox true 187 (cmBox true 187) (pmpBox true 187 CRALP.BulkTrig.J187N2.Cos.out CRALP.BulkTrig.J187N3.Cos.out CRALP.BulkTrig.J187N4.Cos.out CRALP.BulkTrig.J187N5.Cos.out CRALP.BulkTrig.J187N7.Cos.out CRALP.BulkTrig.J187N8.Cos.out CRALP.BulkTrig.J187N9.Cos.out CRALP.BulkTrig.J187N2.Sin.out CRALP.BulkTrig.J187N3.Sin.out CRALP.BulkTrig.J187N4.Sin.out CRALP.BulkTrig.J187N5.Sin.out CRALP.BulkTrig.J187N7.Sin.out CRALP.BulkTrig.J187N8.Sin.out CRALP.BulkTrig.J187N9.Sin.out) lamBox187
    (esB true 187 (gdiv d187.im (twoV 187)) lamBox187)) (CRALP.NativeFormAttachment.hb046 true 187) :=
  hb_box true cmT187 pmpT187 lam187 esT187 (by decide +kernel)
noncomputable def rsB188 : Grid := gdiv d188.im (twoV 188)
def thB188 : Grid := thBox CRALP.BulkTrig.J188N2.Sin.out CRALP.BulkTrig.J188N3.Sin.out CRALP.BulkTrig.J188N4.Sin.out CRALP.BulkTrig.J188N5.Sin.out CRALP.BulkTrig.J188N7.Sin.out CRALP.BulkTrig.J188N8.Sin.out CRALP.BulkTrig.J188N9.Sin.out
noncomputable def aiB188 : Grid := aiBox false 188 rsB188 thB188
theorem ai188 : Encl aiB188 (CRALP.GammaEntries.AI false 188) := ai_box false rs188 th188
theorem hb188 : Encl (hbBox false 188 (cmBox false 188) (pmpBox false 188 CRALP.BulkTrig.J188N2.Cos.out CRALP.BulkTrig.J188N3.Cos.out CRALP.BulkTrig.J188N4.Cos.out CRALP.BulkTrig.J188N5.Cos.out CRALP.BulkTrig.J188N7.Cos.out CRALP.BulkTrig.J188N8.Cos.out CRALP.BulkTrig.J188N9.Cos.out CRALP.BulkTrig.J188N2.Sin.out CRALP.BulkTrig.J188N3.Sin.out CRALP.BulkTrig.J188N4.Sin.out CRALP.BulkTrig.J188N5.Sin.out CRALP.BulkTrig.J188N7.Sin.out CRALP.BulkTrig.J188N8.Sin.out CRALP.BulkTrig.J188N9.Sin.out) lamBox188
    (esB false 188 (gdiv d188.im (twoV 188)) lamBox188)) (CRALP.NativeFormAttachment.hb046 false 188) :=
  hb_box false cmF188 pmpF188 lam188 esF188 (by decide +kernel)
noncomputable def rsB189 : Grid := gdiv d189.im (twoV 189)
def thB189 : Grid := thBox CRALP.BulkTrig.J189N2.Sin.out CRALP.BulkTrig.J189N3.Sin.out CRALP.BulkTrig.J189N4.Sin.out CRALP.BulkTrig.J189N5.Sin.out CRALP.BulkTrig.J189N7.Sin.out CRALP.BulkTrig.J189N8.Sin.out CRALP.BulkTrig.J189N9.Sin.out
noncomputable def aiB189 : Grid := aiBox true 189 rsB189 thB189
theorem ai189 : Encl aiB189 (CRALP.GammaEntries.AI true 189) := ai_box true rs189 th189
theorem hb189 : Encl (hbBox true 189 (cmBox true 189) (pmpBox true 189 CRALP.BulkTrig.J189N2.Cos.out CRALP.BulkTrig.J189N3.Cos.out CRALP.BulkTrig.J189N4.Cos.out CRALP.BulkTrig.J189N5.Cos.out CRALP.BulkTrig.J189N7.Cos.out CRALP.BulkTrig.J189N8.Cos.out CRALP.BulkTrig.J189N9.Cos.out CRALP.BulkTrig.J189N2.Sin.out CRALP.BulkTrig.J189N3.Sin.out CRALP.BulkTrig.J189N4.Sin.out CRALP.BulkTrig.J189N5.Sin.out CRALP.BulkTrig.J189N7.Sin.out CRALP.BulkTrig.J189N8.Sin.out CRALP.BulkTrig.J189N9.Sin.out) lamBox189
    (esB true 189 (gdiv d189.im (twoV 189)) lamBox189)) (CRALP.NativeFormAttachment.hb046 true 189) :=
  hb_box true cmT189 pmpT189 lam189 esT189 (by decide +kernel)
noncomputable def rsB190 : Grid := gdiv d190.im (twoV 190)
def thB190 : Grid := thBox CRALP.BulkTrig.J190N2.Sin.out CRALP.BulkTrig.J190N3.Sin.out CRALP.BulkTrig.J190N4.Sin.out CRALP.BulkTrig.J190N5.Sin.out CRALP.BulkTrig.J190N7.Sin.out CRALP.BulkTrig.J190N8.Sin.out CRALP.BulkTrig.J190N9.Sin.out
noncomputable def aiB190 : Grid := aiBox false 190 rsB190 thB190
theorem ai190 : Encl aiB190 (CRALP.GammaEntries.AI false 190) := ai_box false rs190 th190
theorem hb190 : Encl (hbBox false 190 (cmBox false 190) (pmpBox false 190 CRALP.BulkTrig.J190N2.Cos.out CRALP.BulkTrig.J190N3.Cos.out CRALP.BulkTrig.J190N4.Cos.out CRALP.BulkTrig.J190N5.Cos.out CRALP.BulkTrig.J190N7.Cos.out CRALP.BulkTrig.J190N8.Cos.out CRALP.BulkTrig.J190N9.Cos.out CRALP.BulkTrig.J190N2.Sin.out CRALP.BulkTrig.J190N3.Sin.out CRALP.BulkTrig.J190N4.Sin.out CRALP.BulkTrig.J190N5.Sin.out CRALP.BulkTrig.J190N7.Sin.out CRALP.BulkTrig.J190N8.Sin.out CRALP.BulkTrig.J190N9.Sin.out) lamBox190
    (esB false 190 (gdiv d190.im (twoV 190)) lamBox190)) (CRALP.NativeFormAttachment.hb046 false 190) :=
  hb_box false cmF190 pmpF190 lam190 esF190 (by decide +kernel)
noncomputable def rsB191 : Grid := gdiv d191.im (twoV 191)
def thB191 : Grid := thBox CRALP.BulkTrig.J191N2.Sin.out CRALP.BulkTrig.J191N3.Sin.out CRALP.BulkTrig.J191N4.Sin.out CRALP.BulkTrig.J191N5.Sin.out CRALP.BulkTrig.J191N7.Sin.out CRALP.BulkTrig.J191N8.Sin.out CRALP.BulkTrig.J191N9.Sin.out
noncomputable def aiB191 : Grid := aiBox true 191 rsB191 thB191
theorem ai191 : Encl aiB191 (CRALP.GammaEntries.AI true 191) := ai_box true rs191 th191
theorem hb191 : Encl (hbBox true 191 (cmBox true 191) (pmpBox true 191 CRALP.BulkTrig.J191N2.Cos.out CRALP.BulkTrig.J191N3.Cos.out CRALP.BulkTrig.J191N4.Cos.out CRALP.BulkTrig.J191N5.Cos.out CRALP.BulkTrig.J191N7.Cos.out CRALP.BulkTrig.J191N8.Cos.out CRALP.BulkTrig.J191N9.Cos.out CRALP.BulkTrig.J191N2.Sin.out CRALP.BulkTrig.J191N3.Sin.out CRALP.BulkTrig.J191N4.Sin.out CRALP.BulkTrig.J191N5.Sin.out CRALP.BulkTrig.J191N7.Sin.out CRALP.BulkTrig.J191N8.Sin.out CRALP.BulkTrig.J191N9.Sin.out) lamBox191
    (esB true 191 (gdiv d191.im (twoV 191)) lamBox191)) (CRALP.NativeFormAttachment.hb046 true 191) :=
  hb_box true cmT191 pmpT191 lam191 esT191 (by decide +kernel)
noncomputable def rsB192 : Grid := gdiv d192.im (twoV 192)
def thB192 : Grid := thBox CRALP.BulkTrig.J192N2.Sin.out CRALP.BulkTrig.J192N3.Sin.out CRALP.BulkTrig.J192N4.Sin.out CRALP.BulkTrig.J192N5.Sin.out CRALP.BulkTrig.J192N7.Sin.out CRALP.BulkTrig.J192N8.Sin.out CRALP.BulkTrig.J192N9.Sin.out
noncomputable def aiB192 : Grid := aiBox false 192 rsB192 thB192
theorem ai192 : Encl aiB192 (CRALP.GammaEntries.AI false 192) := ai_box false rs192 th192
theorem hb192 : Encl (hbBox false 192 (cmBox false 192) (pmpBox false 192 CRALP.BulkTrig.J192N2.Cos.out CRALP.BulkTrig.J192N3.Cos.out CRALP.BulkTrig.J192N4.Cos.out CRALP.BulkTrig.J192N5.Cos.out CRALP.BulkTrig.J192N7.Cos.out CRALP.BulkTrig.J192N8.Cos.out CRALP.BulkTrig.J192N9.Cos.out CRALP.BulkTrig.J192N2.Sin.out CRALP.BulkTrig.J192N3.Sin.out CRALP.BulkTrig.J192N4.Sin.out CRALP.BulkTrig.J192N5.Sin.out CRALP.BulkTrig.J192N7.Sin.out CRALP.BulkTrig.J192N8.Sin.out CRALP.BulkTrig.J192N9.Sin.out) lamBox192
    (esB false 192 (gdiv d192.im (twoV 192)) lamBox192)) (CRALP.NativeFormAttachment.hb046 false 192) :=
  hb_box false cmF192 pmpF192 lam192 esF192 (by decide +kernel)
noncomputable def rsB193 : Grid := gdiv d193.im (twoV 193)
def thB193 : Grid := thBox CRALP.BulkTrig.J193N2.Sin.out CRALP.BulkTrig.J193N3.Sin.out CRALP.BulkTrig.J193N4.Sin.out CRALP.BulkTrig.J193N5.Sin.out CRALP.BulkTrig.J193N7.Sin.out CRALP.BulkTrig.J193N8.Sin.out CRALP.BulkTrig.J193N9.Sin.out
noncomputable def aiB193 : Grid := aiBox true 193 rsB193 thB193
theorem ai193 : Encl aiB193 (CRALP.GammaEntries.AI true 193) := ai_box true rs193 th193
theorem hb193 : Encl (hbBox true 193 (cmBox true 193) (pmpBox true 193 CRALP.BulkTrig.J193N2.Cos.out CRALP.BulkTrig.J193N3.Cos.out CRALP.BulkTrig.J193N4.Cos.out CRALP.BulkTrig.J193N5.Cos.out CRALP.BulkTrig.J193N7.Cos.out CRALP.BulkTrig.J193N8.Cos.out CRALP.BulkTrig.J193N9.Cos.out CRALP.BulkTrig.J193N2.Sin.out CRALP.BulkTrig.J193N3.Sin.out CRALP.BulkTrig.J193N4.Sin.out CRALP.BulkTrig.J193N5.Sin.out CRALP.BulkTrig.J193N7.Sin.out CRALP.BulkTrig.J193N8.Sin.out CRALP.BulkTrig.J193N9.Sin.out) lamBox193
    (esB true 193 (gdiv d193.im (twoV 193)) lamBox193)) (CRALP.NativeFormAttachment.hb046 true 193) :=
  hb_box true cmT193 pmpT193 lam193 esT193 (by decide +kernel)
noncomputable def rsB194 : Grid := gdiv d194.im (twoV 194)
def thB194 : Grid := thBox CRALP.BulkTrig.J194N2.Sin.out CRALP.BulkTrig.J194N3.Sin.out CRALP.BulkTrig.J194N4.Sin.out CRALP.BulkTrig.J194N5.Sin.out CRALP.BulkTrig.J194N7.Sin.out CRALP.BulkTrig.J194N8.Sin.out CRALP.BulkTrig.J194N9.Sin.out
noncomputable def aiB194 : Grid := aiBox false 194 rsB194 thB194
theorem ai194 : Encl aiB194 (CRALP.GammaEntries.AI false 194) := ai_box false rs194 th194
theorem hb194 : Encl (hbBox false 194 (cmBox false 194) (pmpBox false 194 CRALP.BulkTrig.J194N2.Cos.out CRALP.BulkTrig.J194N3.Cos.out CRALP.BulkTrig.J194N4.Cos.out CRALP.BulkTrig.J194N5.Cos.out CRALP.BulkTrig.J194N7.Cos.out CRALP.BulkTrig.J194N8.Cos.out CRALP.BulkTrig.J194N9.Cos.out CRALP.BulkTrig.J194N2.Sin.out CRALP.BulkTrig.J194N3.Sin.out CRALP.BulkTrig.J194N4.Sin.out CRALP.BulkTrig.J194N5.Sin.out CRALP.BulkTrig.J194N7.Sin.out CRALP.BulkTrig.J194N8.Sin.out CRALP.BulkTrig.J194N9.Sin.out) lamBox194
    (esB false 194 (gdiv d194.im (twoV 194)) lamBox194)) (CRALP.NativeFormAttachment.hb046 false 194) :=
  hb_box false cmF194 pmpF194 lam194 esF194 (by decide +kernel)
noncomputable def rsB195 : Grid := gdiv d195.im (twoV 195)
def thB195 : Grid := thBox CRALP.BulkTrig.J195N2.Sin.out CRALP.BulkTrig.J195N3.Sin.out CRALP.BulkTrig.J195N4.Sin.out CRALP.BulkTrig.J195N5.Sin.out CRALP.BulkTrig.J195N7.Sin.out CRALP.BulkTrig.J195N8.Sin.out CRALP.BulkTrig.J195N9.Sin.out
noncomputable def aiB195 : Grid := aiBox true 195 rsB195 thB195
theorem ai195 : Encl aiB195 (CRALP.GammaEntries.AI true 195) := ai_box true rs195 th195
theorem hb195 : Encl (hbBox true 195 (cmBox true 195) (pmpBox true 195 CRALP.BulkTrig.J195N2.Cos.out CRALP.BulkTrig.J195N3.Cos.out CRALP.BulkTrig.J195N4.Cos.out CRALP.BulkTrig.J195N5.Cos.out CRALP.BulkTrig.J195N7.Cos.out CRALP.BulkTrig.J195N8.Cos.out CRALP.BulkTrig.J195N9.Cos.out CRALP.BulkTrig.J195N2.Sin.out CRALP.BulkTrig.J195N3.Sin.out CRALP.BulkTrig.J195N4.Sin.out CRALP.BulkTrig.J195N5.Sin.out CRALP.BulkTrig.J195N7.Sin.out CRALP.BulkTrig.J195N8.Sin.out CRALP.BulkTrig.J195N9.Sin.out) lamBox195
    (esB true 195 (gdiv d195.im (twoV 195)) lamBox195)) (CRALP.NativeFormAttachment.hb046 true 195) :=
  hb_box true cmT195 pmpT195 lam195 esT195 (by decide +kernel)
noncomputable def rsB196 : Grid := gdiv d196.im (twoV 196)
def thB196 : Grid := thBox CRALP.BulkTrig.J196N2.Sin.out CRALP.BulkTrig.J196N3.Sin.out CRALP.BulkTrig.J196N4.Sin.out CRALP.BulkTrig.J196N5.Sin.out CRALP.BulkTrig.J196N7.Sin.out CRALP.BulkTrig.J196N8.Sin.out CRALP.BulkTrig.J196N9.Sin.out
noncomputable def aiB196 : Grid := aiBox false 196 rsB196 thB196
theorem ai196 : Encl aiB196 (CRALP.GammaEntries.AI false 196) := ai_box false rs196 th196
theorem hb196 : Encl (hbBox false 196 (cmBox false 196) (pmpBox false 196 CRALP.BulkTrig.J196N2.Cos.out CRALP.BulkTrig.J196N3.Cos.out CRALP.BulkTrig.J196N4.Cos.out CRALP.BulkTrig.J196N5.Cos.out CRALP.BulkTrig.J196N7.Cos.out CRALP.BulkTrig.J196N8.Cos.out CRALP.BulkTrig.J196N9.Cos.out CRALP.BulkTrig.J196N2.Sin.out CRALP.BulkTrig.J196N3.Sin.out CRALP.BulkTrig.J196N4.Sin.out CRALP.BulkTrig.J196N5.Sin.out CRALP.BulkTrig.J196N7.Sin.out CRALP.BulkTrig.J196N8.Sin.out CRALP.BulkTrig.J196N9.Sin.out) lamBox196
    (esB false 196 (gdiv d196.im (twoV 196)) lamBox196)) (CRALP.NativeFormAttachment.hb046 false 196) :=
  hb_box false cmF196 pmpF196 lam196 esF196 (by decide +kernel)
noncomputable def rsB197 : Grid := gdiv d197.im (twoV 197)
def thB197 : Grid := thBox CRALP.BulkTrig.J197N2.Sin.out CRALP.BulkTrig.J197N3.Sin.out CRALP.BulkTrig.J197N4.Sin.out CRALP.BulkTrig.J197N5.Sin.out CRALP.BulkTrig.J197N7.Sin.out CRALP.BulkTrig.J197N8.Sin.out CRALP.BulkTrig.J197N9.Sin.out
noncomputable def aiB197 : Grid := aiBox true 197 rsB197 thB197
theorem ai197 : Encl aiB197 (CRALP.GammaEntries.AI true 197) := ai_box true rs197 th197
theorem hb197 : Encl (hbBox true 197 (cmBox true 197) (pmpBox true 197 CRALP.BulkTrig.J197N2.Cos.out CRALP.BulkTrig.J197N3.Cos.out CRALP.BulkTrig.J197N4.Cos.out CRALP.BulkTrig.J197N5.Cos.out CRALP.BulkTrig.J197N7.Cos.out CRALP.BulkTrig.J197N8.Cos.out CRALP.BulkTrig.J197N9.Cos.out CRALP.BulkTrig.J197N2.Sin.out CRALP.BulkTrig.J197N3.Sin.out CRALP.BulkTrig.J197N4.Sin.out CRALP.BulkTrig.J197N5.Sin.out CRALP.BulkTrig.J197N7.Sin.out CRALP.BulkTrig.J197N8.Sin.out CRALP.BulkTrig.J197N9.Sin.out) lamBox197
    (esB true 197 (gdiv d197.im (twoV 197)) lamBox197)) (CRALP.NativeFormAttachment.hb046 true 197) :=
  hb_box true cmT197 pmpT197 lam197 esT197 (by decide +kernel)
noncomputable def rsB198 : Grid := gdiv d198.im (twoV 198)
def thB198 : Grid := thBox CRALP.BulkTrig.J198N2.Sin.out CRALP.BulkTrig.J198N3.Sin.out CRALP.BulkTrig.J198N4.Sin.out CRALP.BulkTrig.J198N5.Sin.out CRALP.BulkTrig.J198N7.Sin.out CRALP.BulkTrig.J198N8.Sin.out CRALP.BulkTrig.J198N9.Sin.out
noncomputable def aiB198 : Grid := aiBox false 198 rsB198 thB198
theorem ai198 : Encl aiB198 (CRALP.GammaEntries.AI false 198) := ai_box false rs198 th198
theorem hb198 : Encl (hbBox false 198 (cmBox false 198) (pmpBox false 198 CRALP.BulkTrig.J198N2.Cos.out CRALP.BulkTrig.J198N3.Cos.out CRALP.BulkTrig.J198N4.Cos.out CRALP.BulkTrig.J198N5.Cos.out CRALP.BulkTrig.J198N7.Cos.out CRALP.BulkTrig.J198N8.Cos.out CRALP.BulkTrig.J198N9.Cos.out CRALP.BulkTrig.J198N2.Sin.out CRALP.BulkTrig.J198N3.Sin.out CRALP.BulkTrig.J198N4.Sin.out CRALP.BulkTrig.J198N5.Sin.out CRALP.BulkTrig.J198N7.Sin.out CRALP.BulkTrig.J198N8.Sin.out CRALP.BulkTrig.J198N9.Sin.out) lamBox198
    (esB false 198 (gdiv d198.im (twoV 198)) lamBox198)) (CRALP.NativeFormAttachment.hb046 false 198) :=
  hb_box false cmF198 pmpF198 lam198 esF198 (by decide +kernel)
noncomputable def rsB199 : Grid := gdiv d199.im (twoV 199)
def thB199 : Grid := thBox CRALP.BulkTrig.J199N2.Sin.out CRALP.BulkTrig.J199N3.Sin.out CRALP.BulkTrig.J199N4.Sin.out CRALP.BulkTrig.J199N5.Sin.out CRALP.BulkTrig.J199N7.Sin.out CRALP.BulkTrig.J199N8.Sin.out CRALP.BulkTrig.J199N9.Sin.out
noncomputable def aiB199 : Grid := aiBox true 199 rsB199 thB199
theorem ai199 : Encl aiB199 (CRALP.GammaEntries.AI true 199) := ai_box true rs199 th199
theorem hb199 : Encl (hbBox true 199 (cmBox true 199) (pmpBox true 199 CRALP.BulkTrig.J199N2.Cos.out CRALP.BulkTrig.J199N3.Cos.out CRALP.BulkTrig.J199N4.Cos.out CRALP.BulkTrig.J199N5.Cos.out CRALP.BulkTrig.J199N7.Cos.out CRALP.BulkTrig.J199N8.Cos.out CRALP.BulkTrig.J199N9.Cos.out CRALP.BulkTrig.J199N2.Sin.out CRALP.BulkTrig.J199N3.Sin.out CRALP.BulkTrig.J199N4.Sin.out CRALP.BulkTrig.J199N5.Sin.out CRALP.BulkTrig.J199N7.Sin.out CRALP.BulkTrig.J199N8.Sin.out CRALP.BulkTrig.J199N9.Sin.out) lamBox199
    (esB true 199 (gdiv d199.im (twoV 199)) lamBox199)) (CRALP.NativeFormAttachment.hb046 true 199) :=
  hb_box true cmT199 pmpT199 lam199 esT199 (by decide +kernel)
noncomputable def rsB200 : Grid := gdiv d200.im (twoV 200)
def thB200 : Grid := thBox CRALP.BulkTrig.J200N2.Sin.out CRALP.BulkTrig.J200N3.Sin.out CRALP.BulkTrig.J200N4.Sin.out CRALP.BulkTrig.J200N5.Sin.out CRALP.BulkTrig.J200N7.Sin.out CRALP.BulkTrig.J200N8.Sin.out CRALP.BulkTrig.J200N9.Sin.out
noncomputable def aiB200 : Grid := aiBox false 200 rsB200 thB200
theorem ai200 : Encl aiB200 (CRALP.GammaEntries.AI false 200) := ai_box false rs200 th200
theorem hb200 : Encl (hbBox false 200 (cmBox false 200) (pmpBox false 200 CRALP.BulkTrig.J200N2.Cos.out CRALP.BulkTrig.J200N3.Cos.out CRALP.BulkTrig.J200N4.Cos.out CRALP.BulkTrig.J200N5.Cos.out CRALP.BulkTrig.J200N7.Cos.out CRALP.BulkTrig.J200N8.Cos.out CRALP.BulkTrig.J200N9.Cos.out CRALP.BulkTrig.J200N2.Sin.out CRALP.BulkTrig.J200N3.Sin.out CRALP.BulkTrig.J200N4.Sin.out CRALP.BulkTrig.J200N5.Sin.out CRALP.BulkTrig.J200N7.Sin.out CRALP.BulkTrig.J200N8.Sin.out CRALP.BulkTrig.J200N9.Sin.out) lamBox200
    (esB false 200 (gdiv d200.im (twoV 200)) lamBox200)) (CRALP.NativeFormAttachment.hb046 false 200) :=
  hb_box false cmF200 pmpF200 lam200 esF200 (by decide +kernel)
noncomputable def rsB201 : Grid := gdiv d201.im (twoV 201)
def thB201 : Grid := thBox CRALP.BulkTrig.J201N2.Sin.out CRALP.BulkTrig.J201N3.Sin.out CRALP.BulkTrig.J201N4.Sin.out CRALP.BulkTrig.J201N5.Sin.out CRALP.BulkTrig.J201N7.Sin.out CRALP.BulkTrig.J201N8.Sin.out CRALP.BulkTrig.J201N9.Sin.out
noncomputable def aiB201 : Grid := aiBox true 201 rsB201 thB201
theorem ai201 : Encl aiB201 (CRALP.GammaEntries.AI true 201) := ai_box true rs201 th201
theorem hb201 : Encl (hbBox true 201 (cmBox true 201) (pmpBox true 201 CRALP.BulkTrig.J201N2.Cos.out CRALP.BulkTrig.J201N3.Cos.out CRALP.BulkTrig.J201N4.Cos.out CRALP.BulkTrig.J201N5.Cos.out CRALP.BulkTrig.J201N7.Cos.out CRALP.BulkTrig.J201N8.Cos.out CRALP.BulkTrig.J201N9.Cos.out CRALP.BulkTrig.J201N2.Sin.out CRALP.BulkTrig.J201N3.Sin.out CRALP.BulkTrig.J201N4.Sin.out CRALP.BulkTrig.J201N5.Sin.out CRALP.BulkTrig.J201N7.Sin.out CRALP.BulkTrig.J201N8.Sin.out CRALP.BulkTrig.J201N9.Sin.out) lamBox201
    (esB true 201 (gdiv d201.im (twoV 201)) lamBox201)) (CRALP.NativeFormAttachment.hb046 true 201) :=
  hb_box true cmT201 pmpT201 lam201 esT201 (by decide +kernel)
noncomputable def rsB202 : Grid := gdiv d202.im (twoV 202)
def thB202 : Grid := thBox CRALP.BulkTrig.J202N2.Sin.out CRALP.BulkTrig.J202N3.Sin.out CRALP.BulkTrig.J202N4.Sin.out CRALP.BulkTrig.J202N5.Sin.out CRALP.BulkTrig.J202N7.Sin.out CRALP.BulkTrig.J202N8.Sin.out CRALP.BulkTrig.J202N9.Sin.out
noncomputable def aiB202 : Grid := aiBox false 202 rsB202 thB202
theorem ai202 : Encl aiB202 (CRALP.GammaEntries.AI false 202) := ai_box false rs202 th202
theorem hb202 : Encl (hbBox false 202 (cmBox false 202) (pmpBox false 202 CRALP.BulkTrig.J202N2.Cos.out CRALP.BulkTrig.J202N3.Cos.out CRALP.BulkTrig.J202N4.Cos.out CRALP.BulkTrig.J202N5.Cos.out CRALP.BulkTrig.J202N7.Cos.out CRALP.BulkTrig.J202N8.Cos.out CRALP.BulkTrig.J202N9.Cos.out CRALP.BulkTrig.J202N2.Sin.out CRALP.BulkTrig.J202N3.Sin.out CRALP.BulkTrig.J202N4.Sin.out CRALP.BulkTrig.J202N5.Sin.out CRALP.BulkTrig.J202N7.Sin.out CRALP.BulkTrig.J202N8.Sin.out CRALP.BulkTrig.J202N9.Sin.out) lamBox202
    (esB false 202 (gdiv d202.im (twoV 202)) lamBox202)) (CRALP.NativeFormAttachment.hb046 false 202) :=
  hb_box false cmF202 pmpF202 lam202 esF202 (by decide +kernel)
noncomputable def rsB203 : Grid := gdiv d203.im (twoV 203)
def thB203 : Grid := thBox CRALP.BulkTrig.J203N2.Sin.out CRALP.BulkTrig.J203N3.Sin.out CRALP.BulkTrig.J203N4.Sin.out CRALP.BulkTrig.J203N5.Sin.out CRALP.BulkTrig.J203N7.Sin.out CRALP.BulkTrig.J203N8.Sin.out CRALP.BulkTrig.J203N9.Sin.out
noncomputable def aiB203 : Grid := aiBox true 203 rsB203 thB203
theorem ai203 : Encl aiB203 (CRALP.GammaEntries.AI true 203) := ai_box true rs203 th203
theorem hb203 : Encl (hbBox true 203 (cmBox true 203) (pmpBox true 203 CRALP.BulkTrig.J203N2.Cos.out CRALP.BulkTrig.J203N3.Cos.out CRALP.BulkTrig.J203N4.Cos.out CRALP.BulkTrig.J203N5.Cos.out CRALP.BulkTrig.J203N7.Cos.out CRALP.BulkTrig.J203N8.Cos.out CRALP.BulkTrig.J203N9.Cos.out CRALP.BulkTrig.J203N2.Sin.out CRALP.BulkTrig.J203N3.Sin.out CRALP.BulkTrig.J203N4.Sin.out CRALP.BulkTrig.J203N5.Sin.out CRALP.BulkTrig.J203N7.Sin.out CRALP.BulkTrig.J203N8.Sin.out CRALP.BulkTrig.J203N9.Sin.out) lamBox203
    (esB true 203 (gdiv d203.im (twoV 203)) lamBox203)) (CRALP.NativeFormAttachment.hb046 true 203) :=
  hb_box true cmT203 pmpT203 lam203 esT203 (by decide +kernel)
noncomputable def rsB204 : Grid := gdiv d204.im (twoV 204)
def thB204 : Grid := thBox CRALP.BulkTrig.J204N2.Sin.out CRALP.BulkTrig.J204N3.Sin.out CRALP.BulkTrig.J204N4.Sin.out CRALP.BulkTrig.J204N5.Sin.out CRALP.BulkTrig.J204N7.Sin.out CRALP.BulkTrig.J204N8.Sin.out CRALP.BulkTrig.J204N9.Sin.out
noncomputable def aiB204 : Grid := aiBox false 204 rsB204 thB204
theorem ai204 : Encl aiB204 (CRALP.GammaEntries.AI false 204) := ai_box false rs204 th204
theorem hb204 : Encl (hbBox false 204 (cmBox false 204) (pmpBox false 204 CRALP.BulkTrig.J204N2.Cos.out CRALP.BulkTrig.J204N3.Cos.out CRALP.BulkTrig.J204N4.Cos.out CRALP.BulkTrig.J204N5.Cos.out CRALP.BulkTrig.J204N7.Cos.out CRALP.BulkTrig.J204N8.Cos.out CRALP.BulkTrig.J204N9.Cos.out CRALP.BulkTrig.J204N2.Sin.out CRALP.BulkTrig.J204N3.Sin.out CRALP.BulkTrig.J204N4.Sin.out CRALP.BulkTrig.J204N5.Sin.out CRALP.BulkTrig.J204N7.Sin.out CRALP.BulkTrig.J204N8.Sin.out CRALP.BulkTrig.J204N9.Sin.out) lamBox204
    (esB false 204 (gdiv d204.im (twoV 204)) lamBox204)) (CRALP.NativeFormAttachment.hb046 false 204) :=
  hb_box false cmF204 pmpF204 lam204 esF204 (by decide +kernel)
noncomputable def rsB205 : Grid := gdiv d205.im (twoV 205)
def thB205 : Grid := thBox CRALP.BulkTrig.J205N2.Sin.out CRALP.BulkTrig.J205N3.Sin.out CRALP.BulkTrig.J205N4.Sin.out CRALP.BulkTrig.J205N5.Sin.out CRALP.BulkTrig.J205N7.Sin.out CRALP.BulkTrig.J205N8.Sin.out CRALP.BulkTrig.J205N9.Sin.out
noncomputable def aiB205 : Grid := aiBox true 205 rsB205 thB205
theorem ai205 : Encl aiB205 (CRALP.GammaEntries.AI true 205) := ai_box true rs205 th205
theorem hb205 : Encl (hbBox true 205 (cmBox true 205) (pmpBox true 205 CRALP.BulkTrig.J205N2.Cos.out CRALP.BulkTrig.J205N3.Cos.out CRALP.BulkTrig.J205N4.Cos.out CRALP.BulkTrig.J205N5.Cos.out CRALP.BulkTrig.J205N7.Cos.out CRALP.BulkTrig.J205N8.Cos.out CRALP.BulkTrig.J205N9.Cos.out CRALP.BulkTrig.J205N2.Sin.out CRALP.BulkTrig.J205N3.Sin.out CRALP.BulkTrig.J205N4.Sin.out CRALP.BulkTrig.J205N5.Sin.out CRALP.BulkTrig.J205N7.Sin.out CRALP.BulkTrig.J205N8.Sin.out CRALP.BulkTrig.J205N9.Sin.out) lamBox205
    (esB true 205 (gdiv d205.im (twoV 205)) lamBox205)) (CRALP.NativeFormAttachment.hb046 true 205) :=
  hb_box true cmT205 pmpT205 lam205 esT205 (by decide +kernel)

end CRALP.EntryBoxes

#print axioms CRALP.EntryBoxes.ai086
#print axioms CRALP.EntryBoxes.hb086
#print axioms CRALP.EntryBoxes.ai087
#print axioms CRALP.EntryBoxes.hb087
#print axioms CRALP.EntryBoxes.ai088
#print axioms CRALP.EntryBoxes.hb088
#print axioms CRALP.EntryBoxes.ai089
#print axioms CRALP.EntryBoxes.hb089
#print axioms CRALP.EntryBoxes.ai090
#print axioms CRALP.EntryBoxes.hb090
#print axioms CRALP.EntryBoxes.ai091
#print axioms CRALP.EntryBoxes.hb091
#print axioms CRALP.EntryBoxes.ai092
#print axioms CRALP.EntryBoxes.hb092
#print axioms CRALP.EntryBoxes.ai093
#print axioms CRALP.EntryBoxes.hb093
#print axioms CRALP.EntryBoxes.ai094
#print axioms CRALP.EntryBoxes.hb094
#print axioms CRALP.EntryBoxes.ai095
#print axioms CRALP.EntryBoxes.hb095
#print axioms CRALP.EntryBoxes.ai096
#print axioms CRALP.EntryBoxes.hb096
#print axioms CRALP.EntryBoxes.ai097
#print axioms CRALP.EntryBoxes.hb097
#print axioms CRALP.EntryBoxes.ai098
#print axioms CRALP.EntryBoxes.hb098
#print axioms CRALP.EntryBoxes.ai099
#print axioms CRALP.EntryBoxes.hb099
#print axioms CRALP.EntryBoxes.ai100
#print axioms CRALP.EntryBoxes.hb100
#print axioms CRALP.EntryBoxes.ai101
#print axioms CRALP.EntryBoxes.hb101
#print axioms CRALP.EntryBoxes.ai102
#print axioms CRALP.EntryBoxes.hb102
#print axioms CRALP.EntryBoxes.ai103
#print axioms CRALP.EntryBoxes.hb103
#print axioms CRALP.EntryBoxes.ai104
#print axioms CRALP.EntryBoxes.hb104
#print axioms CRALP.EntryBoxes.ai105
#print axioms CRALP.EntryBoxes.hb105
#print axioms CRALP.EntryBoxes.ai106
#print axioms CRALP.EntryBoxes.hb106
#print axioms CRALP.EntryBoxes.ai107
#print axioms CRALP.EntryBoxes.hb107
#print axioms CRALP.EntryBoxes.ai108
#print axioms CRALP.EntryBoxes.hb108
#print axioms CRALP.EntryBoxes.ai109
#print axioms CRALP.EntryBoxes.hb109
#print axioms CRALP.EntryBoxes.ai110
#print axioms CRALP.EntryBoxes.hb110
#print axioms CRALP.EntryBoxes.ai111
#print axioms CRALP.EntryBoxes.hb111
#print axioms CRALP.EntryBoxes.ai112
#print axioms CRALP.EntryBoxes.hb112
#print axioms CRALP.EntryBoxes.ai113
#print axioms CRALP.EntryBoxes.hb113
#print axioms CRALP.EntryBoxes.ai114
#print axioms CRALP.EntryBoxes.hb114
#print axioms CRALP.EntryBoxes.ai115
#print axioms CRALP.EntryBoxes.hb115
#print axioms CRALP.EntryBoxes.ai116
#print axioms CRALP.EntryBoxes.hb116
#print axioms CRALP.EntryBoxes.ai117
#print axioms CRALP.EntryBoxes.hb117
#print axioms CRALP.EntryBoxes.ai118
#print axioms CRALP.EntryBoxes.hb118
#print axioms CRALP.EntryBoxes.ai119
#print axioms CRALP.EntryBoxes.hb119
#print axioms CRALP.EntryBoxes.ai120
#print axioms CRALP.EntryBoxes.hb120
#print axioms CRALP.EntryBoxes.ai121
#print axioms CRALP.EntryBoxes.hb121
#print axioms CRALP.EntryBoxes.ai122
#print axioms CRALP.EntryBoxes.hb122
#print axioms CRALP.EntryBoxes.ai123
#print axioms CRALP.EntryBoxes.hb123
#print axioms CRALP.EntryBoxes.ai124
#print axioms CRALP.EntryBoxes.hb124
#print axioms CRALP.EntryBoxes.ai125
#print axioms CRALP.EntryBoxes.hb125
#print axioms CRALP.EntryBoxes.ai126
#print axioms CRALP.EntryBoxes.hb126
#print axioms CRALP.EntryBoxes.ai127
#print axioms CRALP.EntryBoxes.hb127
#print axioms CRALP.EntryBoxes.ai128
#print axioms CRALP.EntryBoxes.hb128
#print axioms CRALP.EntryBoxes.ai129
#print axioms CRALP.EntryBoxes.hb129
#print axioms CRALP.EntryBoxes.ai130
#print axioms CRALP.EntryBoxes.hb130
#print axioms CRALP.EntryBoxes.ai131
#print axioms CRALP.EntryBoxes.hb131
#print axioms CRALP.EntryBoxes.ai132
#print axioms CRALP.EntryBoxes.hb132
#print axioms CRALP.EntryBoxes.ai133
#print axioms CRALP.EntryBoxes.hb133
#print axioms CRALP.EntryBoxes.ai134
#print axioms CRALP.EntryBoxes.hb134
#print axioms CRALP.EntryBoxes.ai135
#print axioms CRALP.EntryBoxes.hb135
#print axioms CRALP.EntryBoxes.ai136
#print axioms CRALP.EntryBoxes.hb136
#print axioms CRALP.EntryBoxes.ai137
#print axioms CRALP.EntryBoxes.hb137
#print axioms CRALP.EntryBoxes.ai138
#print axioms CRALP.EntryBoxes.hb138
#print axioms CRALP.EntryBoxes.ai139
#print axioms CRALP.EntryBoxes.hb139
#print axioms CRALP.EntryBoxes.ai140
#print axioms CRALP.EntryBoxes.hb140
#print axioms CRALP.EntryBoxes.ai141
#print axioms CRALP.EntryBoxes.hb141
#print axioms CRALP.EntryBoxes.ai142
#print axioms CRALP.EntryBoxes.hb142
#print axioms CRALP.EntryBoxes.ai143
#print axioms CRALP.EntryBoxes.hb143
#print axioms CRALP.EntryBoxes.ai144
#print axioms CRALP.EntryBoxes.hb144
#print axioms CRALP.EntryBoxes.ai145
#print axioms CRALP.EntryBoxes.hb145
#print axioms CRALP.EntryBoxes.ai146
#print axioms CRALP.EntryBoxes.hb146
#print axioms CRALP.EntryBoxes.ai147
#print axioms CRALP.EntryBoxes.hb147
#print axioms CRALP.EntryBoxes.ai148
#print axioms CRALP.EntryBoxes.hb148
#print axioms CRALP.EntryBoxes.ai149
#print axioms CRALP.EntryBoxes.hb149
#print axioms CRALP.EntryBoxes.ai150
#print axioms CRALP.EntryBoxes.hb150
#print axioms CRALP.EntryBoxes.ai151
#print axioms CRALP.EntryBoxes.hb151
#print axioms CRALP.EntryBoxes.ai152
#print axioms CRALP.EntryBoxes.hb152
#print axioms CRALP.EntryBoxes.ai153
#print axioms CRALP.EntryBoxes.hb153
#print axioms CRALP.EntryBoxes.ai154
#print axioms CRALP.EntryBoxes.hb154
#print axioms CRALP.EntryBoxes.ai155
#print axioms CRALP.EntryBoxes.hb155
#print axioms CRALP.EntryBoxes.ai156
#print axioms CRALP.EntryBoxes.hb156
#print axioms CRALP.EntryBoxes.ai157
#print axioms CRALP.EntryBoxes.hb157
#print axioms CRALP.EntryBoxes.ai158
#print axioms CRALP.EntryBoxes.hb158
#print axioms CRALP.EntryBoxes.ai159
#print axioms CRALP.EntryBoxes.hb159
#print axioms CRALP.EntryBoxes.ai160
#print axioms CRALP.EntryBoxes.hb160
#print axioms CRALP.EntryBoxes.ai161
#print axioms CRALP.EntryBoxes.hb161
#print axioms CRALP.EntryBoxes.ai162
#print axioms CRALP.EntryBoxes.hb162
#print axioms CRALP.EntryBoxes.ai163
#print axioms CRALP.EntryBoxes.hb163
#print axioms CRALP.EntryBoxes.ai164
#print axioms CRALP.EntryBoxes.hb164
#print axioms CRALP.EntryBoxes.ai165
#print axioms CRALP.EntryBoxes.hb165
#print axioms CRALP.EntryBoxes.ai166
#print axioms CRALP.EntryBoxes.hb166
#print axioms CRALP.EntryBoxes.ai167
#print axioms CRALP.EntryBoxes.hb167
#print axioms CRALP.EntryBoxes.ai168
#print axioms CRALP.EntryBoxes.hb168
#print axioms CRALP.EntryBoxes.ai169
#print axioms CRALP.EntryBoxes.hb169
#print axioms CRALP.EntryBoxes.ai170
#print axioms CRALP.EntryBoxes.hb170
#print axioms CRALP.EntryBoxes.ai171
#print axioms CRALP.EntryBoxes.hb171
#print axioms CRALP.EntryBoxes.ai172
#print axioms CRALP.EntryBoxes.hb172
#print axioms CRALP.EntryBoxes.ai173
#print axioms CRALP.EntryBoxes.hb173
#print axioms CRALP.EntryBoxes.ai174
#print axioms CRALP.EntryBoxes.hb174
#print axioms CRALP.EntryBoxes.ai175
#print axioms CRALP.EntryBoxes.hb175
#print axioms CRALP.EntryBoxes.ai176
#print axioms CRALP.EntryBoxes.hb176
#print axioms CRALP.EntryBoxes.ai177
#print axioms CRALP.EntryBoxes.hb177
#print axioms CRALP.EntryBoxes.ai178
#print axioms CRALP.EntryBoxes.hb178
#print axioms CRALP.EntryBoxes.ai179
#print axioms CRALP.EntryBoxes.hb179
#print axioms CRALP.EntryBoxes.ai180
#print axioms CRALP.EntryBoxes.hb180
#print axioms CRALP.EntryBoxes.ai181
#print axioms CRALP.EntryBoxes.hb181
#print axioms CRALP.EntryBoxes.ai182
#print axioms CRALP.EntryBoxes.hb182
#print axioms CRALP.EntryBoxes.ai183
#print axioms CRALP.EntryBoxes.hb183
#print axioms CRALP.EntryBoxes.ai184
#print axioms CRALP.EntryBoxes.hb184
#print axioms CRALP.EntryBoxes.ai185
#print axioms CRALP.EntryBoxes.hb185
#print axioms CRALP.EntryBoxes.ai186
#print axioms CRALP.EntryBoxes.hb186
#print axioms CRALP.EntryBoxes.ai187
#print axioms CRALP.EntryBoxes.hb187
#print axioms CRALP.EntryBoxes.ai188
#print axioms CRALP.EntryBoxes.hb188
#print axioms CRALP.EntryBoxes.ai189
#print axioms CRALP.EntryBoxes.hb189
#print axioms CRALP.EntryBoxes.ai190
#print axioms CRALP.EntryBoxes.hb190
#print axioms CRALP.EntryBoxes.ai191
#print axioms CRALP.EntryBoxes.hb191
#print axioms CRALP.EntryBoxes.ai192
#print axioms CRALP.EntryBoxes.hb192
#print axioms CRALP.EntryBoxes.ai193
#print axioms CRALP.EntryBoxes.hb193
#print axioms CRALP.EntryBoxes.ai194
#print axioms CRALP.EntryBoxes.hb194
#print axioms CRALP.EntryBoxes.ai195
#print axioms CRALP.EntryBoxes.hb195
#print axioms CRALP.EntryBoxes.ai196
#print axioms CRALP.EntryBoxes.hb196
#print axioms CRALP.EntryBoxes.ai197
#print axioms CRALP.EntryBoxes.hb197
#print axioms CRALP.EntryBoxes.ai198
#print axioms CRALP.EntryBoxes.hb198
#print axioms CRALP.EntryBoxes.ai199
#print axioms CRALP.EntryBoxes.hb199
#print axioms CRALP.EntryBoxes.ai200
#print axioms CRALP.EntryBoxes.hb200
#print axioms CRALP.EntryBoxes.ai201
#print axioms CRALP.EntryBoxes.hb201
#print axioms CRALP.EntryBoxes.ai202
#print axioms CRALP.EntryBoxes.hb202
#print axioms CRALP.EntryBoxes.ai203
#print axioms CRALP.EntryBoxes.hb203
#print axioms CRALP.EntryBoxes.ai204
#print axioms CRALP.EntryBoxes.hb204
#print axioms CRALP.EntryBoxes.ai205
#print axioms CRALP.EntryBoxes.hb205
