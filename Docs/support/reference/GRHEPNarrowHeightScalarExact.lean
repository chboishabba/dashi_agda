import GRHEPNarrowSpectralExact
import GRHEPScalarIntervalExact

/-! Johl Brown / DASHI. Original EP Lemma30 directed scalar cells,
on the actual narrowLowBudget/narrowHighBudget. Exact integer search,
pinned Mathlib Taylor remainder and ordinary norm_num proof premises.
No floating oracle, native_decide or extra analytic hypothesis.
Ernvall-Hytönen–Palojärvi and Mathlib attribution retained.
Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPNarrowHeightScalarExact
open Dashi.GRHEPNarrowSpectralExact Dashi.GRHEPNarrowCutoffExact
open Dashi.GRHEPScalarIntervalExact
open Complex Zeta23 Zeta23.ThmE Dashi.GRHEPBoundedHeightExact
open Dashi.GRHEPDivisorFiberExact
set_option maxHeartbeats 4000000

def epCutoff (L : ℝ) := Real.exp (0.577*L)+9.509
def lemma30Target (L Q : ℝ) :=
  L^2/(6*Real.pi)+(0.184*Q-0.337)*L+1.693*Q+11.946
def lowSlope (L : ℝ) :=
  0.184*L+1.693-0.402-(Real.log (epCutoff L)-Real.log b)/Real.pi-0.5
def highSlope (L : ℝ) :=
  0.184*L+1.693-0.402-(Real.log (epCutoff L)-Real.log b+1)/Real.pi-3*0.022*0.54
private def tailBase : ℝ :=
  0.402*realWidthBudget 1 b+
  (realWidthPrimitive 1 100000-realWidthPrimitive 1 b)/Real.pi-
  ((Real.log 100000)^2/2+(1-Real.log (2*Real.pi)-1)*Real.log 100000)/Real.pi+
  3*0.022*(0.54*(1-Real.log (2*Real.pi)+Real.log 100000+2)+2.1)
private def tailC0 : ℝ :=
  lemma30Target 32 1-tailBase-
    ((0.577*32+0.001)^2/2+(1-Real.log (2*Real.pi))*(0.577*32+0.001)+
      (1-Real.log (2*Real.pi))-1)/Real.pi
private def tailC1 : ℝ :=
  2*32/(6*Real.pi)+(0.184-0.337)-
    0.577*(0.577*32+0.001+(1-Real.log (2*Real.pi)))/Real.pi
private def tailC2 : ℝ := 1/(6*Real.pi)-0.577^2/(2*Real.pi)

private theorem expPoint0 : IB (Real.exp (1.837877066309)) (6.283185306549) (6.28318530655) := by
  apply exp_point32 (p:=(1.05911500485753081382)) (q:=(1.05911500485753081383))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint1 : IB (Real.exp (1.83787706651)) (6.283185307812) (6.283185307813) := by
  apply exp_point32 (p:=(1.05911500486418337995)) (q:=(1.05911500486418337996))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint2 : IB (Real.exp (0.765467842039)) (2.149999999783) (2.149999999784) := by
  apply exp_point32 (p:=(1.02420926906976965311)) (q:=(1.02420926906976965312))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint3 : IB (Real.exp (0.76546784224)) (2.150000000215) (2.150000000216) := by
  apply exp_point32 (p:=(1.02420926907620296758)) (q:=(1.02420926907620296759))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint4 : IB (Real.exp (0.39994592286)) (1.491744026209) (1.49174402621) := by
  apply exp_point32 (p:=(1.01257674037499633101)) (q:=(1.01257674037499633102))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint5 : IB (Real.exp (11.54)) (102744.438050708147) (102744.438050708148) := by
  apply exp_point32 (p:=(1.43422552544992318893)) (q:=(1.43422552544992318894))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint6 : IB (Real.exp (2.397962909157)) (11.000744025106) (11.000744025107) := by
  apply exp_point32 (p:=(1.07781553594571251895)) (q:=(1.07781553594571251896))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint7 : IB (Real.exp (11.54009254584)) (102753.947061035765) (102753.947061035766) := by
  apply exp_point32 (p:=(1.4342296733186086923)) (q:=(1.43422967331860869231))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint8 : IB (Real.exp (0.646630385494)) (1.909097057459) (1.90909705746) := by
  apply exp_point32 (p:=(1.02041274718291645729)) (q:=(1.0204127471829164573))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint9 : IB (Real.exp (0.693142314656)) (1.999990268215) (1.999990268216) := by
  apply exp_point32 (p:=(1.02189699326496076316)) (q:=(1.02189699326496076317))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint10 : IB (Real.exp (-0.430782916193)) (0.649999999934) (0.649999999935) := by
  apply exp_point32 (p:=(0.98662824089336072095)) (q:=(0.98662824089336072096))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint11 : IB (Real.exp (-0.430782915992)) (0.650000000065) (0.650000000066) := by
  apply exp_point32 (p:=(0.98662824089955797959)) (q:=(0.9866282408995579796))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint12 : IB (Real.exp (-0.773189888335)) (0.461538461491) (0.461538461492) := by
  apply exp_point32 (p:=(0.97612738466538372156)) (q:=(0.97612738466538372157))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint13 : IB (Real.exp (-0.773189888132)) (0.461538461585) (0.461538461586) := by
  apply exp_point32 (p:=(0.97612738467157602966)) (q:=(0.97612738467157602967))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint14 : IB (Real.exp (2.525788164533)) (12.500744024951) (12.500744024952) := by
  apply exp_point32 (p:=(1.08212952284595989812)) (q:=(1.08212952284595989813))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint15 : IB (Real.exp (11.540107143713)) (102755.447061053589) (102755.44706105359) := by
  apply exp_point32 (p:=(1.43423032759071492438)) (q:=(1.4342303275907149244))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint16 : IB (Real.exp (5.96997296143)) (391.495085139514) (391.495085139515) := by
  apply exp_point32 (p:=(1.20509892022302449899)) (q:=(1.205098920223024499))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint17 : IB (Real.exp (5.993971614736)) (401.00408518001) (401.004085180011) := by
  apply exp_point32 (p:=(1.20600303267835366707)) (q:=(1.20600303267835366708))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint18 : IB (Real.exp (0.691899532581)) (1.99750626002) (1.997506260021) := by
  apply exp_point32 (p:=(1.02185730668356449833)) (q:=(1.02185730668356449834))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint19 : IB (Real.exp (5.997705246323)) (402.504085180144) (402.504085180145) := by
  apply exp_point32 (p:=(1.20614375248178081603)) (q:=(1.20614375248178081604))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint20 : IB (Real.exp (3.184959442145)) (24.166308252342) (24.166308252343) := by
  apply exp_point32 (p:=(1.10465159053380170006)) (q:=(1.10465159053380170007))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint21 : IB (Real.exp (3.516764876099)) (33.675308255712) (33.675308255713) := by
  apply exp_point32 (p:=(1.11616522310495747696)) (q:=(1.11616522310495747697))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint22 : IB (Real.exp (0.678188176543)) (1.970304652126) (1.970304652127) := by
  apply exp_point32 (p:=(1.02141955518186747213)) (q:=(1.02141955518186747214))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint23 : IB (Real.exp (3.560344366455)) (35.175308255864) (35.175308255865) := by
  apply exp_point32 (p:=(1.1176863183653058245)) (q:=(1.11768631836530582451))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint24 : IB (Real.exp (3.516764875898)) (33.675308248943) (33.675308248944) := by
  apply exp_point32 (p:=(1.11616522309794656416)) (q:=(1.11616522309794656417))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint25 : IB (Real.exp (0.678188176341)) (1.970304651728) (1.970304651729) := by
  apply exp_point32 (p:=(1.02141955517541976118)) (q:=(1.02141955517541976119))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint26 : IB (Real.exp (3.560344366254)) (35.175308248794) (35.175308248795) := by
  apply exp_point32 (p:=(1.11768631835828535732)) (q:=(1.11768631835828535733))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint27 : IB (Real.exp (4.577466201788)) (97.26762517286) (97.267625172861) := by
  apply exp_point32 (p:=(1.15378266539889245305)) (q:=(1.15378266539889245306))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint28 : IB (Real.exp (4.670739037249)) (106.776625183547) (106.776625183548) := by
  apply exp_point32 (p:=(1.15715058953393600551)) (q:=(1.15715058953393600552))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint29 : IB (Real.exp (0.688453509786)) (1.990634654569) (1.99063465457) := by
  apply exp_point32 (p:=(1.02174727062183707495)) (q:=(1.02174727062183707496))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint30 : IB (Real.exp (4.684689296766)) (108.276625183708) (108.276625183709) := by
  apply exp_point32 (p:=(1.15765515422683416194)) (q:=(1.15765515422683416195))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint31 : IB (Real.exp (4.577466201787)) (97.267625172763) (97.267625172764) := by
  apply exp_point32 (p:=(1.15378266539885639735)) (q:=(1.15378266539885639736))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint32 : IB (Real.exp (4.670739037047)) (106.776625161979) (106.77662516198) := by
  apply exp_point32 (p:=(1.15715058952663149241)) (q:=(1.15715058952663149242))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint33 : IB (Real.exp (0.688453509585)) (1.990634654169) (1.99063465417) := by
  apply exp_point32 (p:=(1.02174727061541922491)) (q:=(1.02174727061541922492))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint34 : IB (Real.exp (4.684689296564)) (108.276625161836) (108.276625161837) := by
  apply exp_point32 (p:=(1.15765515421952646377)) (q:=(1.15765515421952646378))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint35 : IB (Real.exp (5.993971614535)) (401.004085099408) (401.004085099409) := by
  apply exp_point32 (p:=(1.20600303267077846052)) (q:=(1.20600303267077846053))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint36 : IB (Real.exp (0.691899532379)) (1.997506259616) (1.997506259617) := by
  apply exp_point32 (p:=(1.02185730667711402408)) (q:=(1.02185730667711402409))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint37 : IB (Real.exp (5.997705246122)) (402.504085099241) (402.504085099242) := by
  apply exp_point32 (p:=(1.20614375247420472558)) (q:=(1.20614375247420472559))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint38 : IB (Real.exp (8.754986480715)) (6342.234820808323) (6342.234820808324) := by
  apply exp_point32 (p:=(1.31468004931846530943)) (q:=(1.31468004931846530944))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint39 : IB (Real.exp (8.756484671737)) (6351.743821447327) (6351.743821447328) := by
  apply exp_point32 (p:=(1.31474160206706591309)) (q:=(1.3147416020670659131))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint40 : IB (Real.exp (0.693068459022)) (1.999842563121) (1.999842563122) := by
  apply exp_point32 (p:=(1.02189463474110997858)) (q:=(1.02189463474110997859))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint41 : IB (Real.exp (8.756720799477)) (6353.24382144978) (6353.243821449781) := by
  apply exp_point32 (p:=(1.31475130357045890379)) (q:=(1.3147513035704589038))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint42 : IB (Real.exp (7.362479721073)) (1575.739115827754) (1575.739115827755) := by
  apply exp_point32 (p:=(1.25869754423868033928)) (q:=(1.25869754423868033929))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint43 : IB (Real.exp (7.368496214115)) (1585.248115986754) (1585.248115986755) := by
  apply exp_point32 (p:=(1.25893422101920176152)) (q:=(1.25893422101920176153))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint44 : IB (Real.exp (0.69283172287)) (1.999369184123) (1.999369184124) := by
  apply exp_point32 (p:=(1.02188707478771248438)) (q:=(1.02188707478771248439))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint45 : IB (Real.exp (7.369441990845)) (1586.748115986867) (1586.748115986868) := by
  apply exp_point32 (p:=(1.25897143002815367932)) (q:=(1.25897143002815367933))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint46 : IB (Real.exp (6.666226341252)) (785.426075012325) (785.426075012326) := by
  apply exp_point32 (p:=(1.23160669511392868605)) (q:=(1.23160669511392868606))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint47 : IB (Real.exp (6.678260444769)) (794.935075092402) (794.935075092403) := by
  apply exp_point32 (p:=(1.23206994729201792665)) (q:=(1.23206994729201792666))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint48 : IB (Real.exp (0.692518000584)) (1.998742035832) (1.998742035833) := by
  apply exp_point32 (p:=(1.02187705643841111051)) (q:=(1.02187705643841111052))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint49 : IB (Real.exp (6.680145613275)) (796.435075092428) (796.435075092429) := by
  apply exp_point32 (p:=(1.23214253253823237381)) (q:=(1.23214253253823237382))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint50 : IB (Real.exp (6.666226341251)) (785.42607501154) (785.426075011541) := by
  apply exp_point32 (p:=(1.23160669511389019834)) (q:=(1.23160669511389019835))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint51 : IB (Real.exp (6.678260444567)) (794.935074931825) (794.935074931826) := by
  apply exp_point32 (p:=(1.23206994728424048511)) (q:=(1.23206994728424048512))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint52 : IB (Real.exp (0.692518000383)) (1.99874203543) (1.998742035431) := by
  apply exp_point32 (p:=(1.02187705643199244525)) (q:=(1.02187705643199244526))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint53 : IB (Real.exp (6.680145613073)) (796.435074931548) (796.435074931549) := by
  apply exp_point32 (p:=(1.23214253253045447407)) (q:=(1.23214253253045447408))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint54 : IB (Real.exp (7.362479721072)) (1575.739115826178) (1575.739115826179) := by
  apply exp_point32 (p:=(1.25869754423864100499)) (q:=(1.258697544238641005))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint55 : IB (Real.exp (7.368496213913)) (1585.248115666534) (1585.248115666535) := by
  apply exp_point32 (p:=(1.25893422101125473925)) (q:=(1.25893422101125473926))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint56 : IB (Real.exp (0.692831722668)) (1.999369183719) (1.99936918372) := by
  apply exp_point32 (p:=(1.02188707478126182222)) (q:=(1.02188707478126182223))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint57 : IB (Real.exp (7.369441990643)) (1586.748115666344) (1586.748115666345) := by
  apply exp_point32 (p:=(1.25897143002020642217)) (q:=(1.25897143002020642218))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint58 : IB (Real.exp (8.058733100894)) (3161.282570241468) (3161.282570241469) := by
  apply exp_point32 (p:=(1.28638429310091447457)) (q:=(1.28638429310091447458))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint59 : IB (Real.exp (8.061736542501)) (3170.791570559892) (3170.791570559893) := by
  apply exp_point32 (p:=(1.2865050356455158891)) (q:=(1.28650503564551588911))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint60 : IB (Real.exp (0.692989478896)) (1.99968462154) (1.999684621541) := by
  apply exp_point32 (p:=(1.02189211257650341306)) (q:=(1.02189211257650341307))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint61 : IB (Real.exp (8.062209498631)) (3172.291570559277) (3172.291570559278) := by
  apply exp_point32 (p:=(1.2865240501748719031)) (q:=(1.28652405017487190311))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint62 : IB (Real.exp (8.058733100893)) (3161.282570238307) (3161.282570238308) := by
  apply exp_point32 (p:=(1.28638429310087427506)) (q:=(1.28638429310087427507))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint63 : IB (Real.exp (8.061736542299)) (3170.791569919392) (3170.791569919393) := by
  apply exp_point32 (p:=(1.28650503563739482606)) (q:=(1.28650503563739482607))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint64 : IB (Real.exp (0.692989478694)) (1.999684621136) (1.999684621137) := by
  apply exp_point32 (p:=(1.0218921125700527191)) (q:=(1.02189211257005271911))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint65 : IB (Real.exp (8.062209498429)) (3172.291569918474) (3172.291569918475) := by
  apply exp_point32 (p:=(1.28652405016675072003)) (q:=(1.28652405016675072004))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint66 : IB (Real.exp (8.406859790805)) (4477.677567156876) (4477.677567156877) := by
  apply exp_point32 (p:=(1.30045521487533826753)) (q:=(1.30045521487533826754))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint67 : IB (Real.exp (8.408981184699)) (4487.18656760877) (4487.186567608771) := by
  apply exp_point32 (p:=(1.30054142953780313833)) (q:=(1.30054142953780313834))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint68 : IB (Real.exp (0.693035746056)) (1.999777143409) (1.99977714341) := by
  apply exp_point32 (p:=(1.02189359007900513897)) (q:=(1.02189359007900513898))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint69 : IB (Real.exp (8.409315414025)) (4488.686567608929) (4488.68656760893) := by
  apply exp_point32 (p:=(1.30055501333016177668)) (q:=(1.30055501333016177669))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint70 : IB (Real.exp (8.406859790804)) (4477.677567152399) (4477.6775671524) := by
  apply exp_point32 (p:=(1.30045521487529762831)) (q:=(1.30045521487529762832))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint71 : IB (Real.exp (8.408981184497)) (4487.186566702358) (4487.186566702359) := by
  apply exp_point32 (p:=(1.30054142952959347056)) (q:=(1.30054142952959347057))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint72 : IB (Real.exp (0.693035745855)) (1.999777143007) (1.999777143008) := by
  apply exp_point32 (p:=(1.02189359007258636985)) (q:=(1.02189359007258636986))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint73 : IB (Real.exp (8.409315413823)) (4488.686566702214) (4488.686566702215) := by
  apply exp_point32 (p:=(1.30055501332195202315)) (q:=(1.30055501332195202316))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint74 : IB (Real.exp (8.756484671536)) (6351.743820170627) (6351.743820170628) := by
  apply exp_point32 (p:=(1.3147416020588076924)) (q:=(1.31474160205880769241))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint75 : IB (Real.exp (0.693068458821)) (1.999842562719) (1.99984256272) := by
  apply exp_point32 (p:=(1.0218946347346912029)) (q:=(1.02189463473469120291))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint76 : IB (Real.exp (8.756720799276)) (6353.243820172778) (6353.243820172779) := by
  apply exp_point32 (p:=(1.31475130356220062217)) (q:=(1.31475130356220062218))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint77 : IB (Real.exp (10.147493240358)) (25527.03180258599) (25527.031802585991) := by
  apply exp_point32 (p:=(1.37315246223147623361)) (q:=(1.37315246223147623362))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint78 : IB (Real.exp (10.147865678172)) (25536.540805154602) (25536.540805154603) := by
  apply exp_point32 (p:=(1.37316844400889578231)) (q:=(1.37316844400889578232))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint79 : IB (Real.exp (0.693127600683)) (1.999960840629) (1.99996084063) := by
  apply exp_point32 (p:=(1.02189652338491980127)) (q:=(1.02189652338491980128))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint80 : IB (Real.exp (10.147924415804)) (25538.040805143761) (25538.040805143762) := by
  apply exp_point32 (p:=(1.37317096453191962485)) (q:=(1.37317096453191962487))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint81 : IB (Real.exp (9.451239860537)) (12723.931388152179) (12723.93138815218) := by
  apply exp_point32 (p:=(1.34359820882892876167)) (q:=(1.34359820882892876168))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint82 : IB (Real.exp (9.451986913438)) (12733.440389429079) (12733.44038942908) := by
  apply exp_point32 (p:=(1.34362957603693252215)) (q:=(1.34362957603693252216))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint83 : IB (Real.exp (0.693107913204)) (1.99992146683) (1.999921466831) := by
  apply exp_point32 (p:=(1.02189589467991494175)) (q:=(1.02189589467991494176))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint84 : IB (Real.exp (9.452104706557)) (12734.940389431256) (12734.940389431257) := by
  apply exp_point32 (p:=(1.34363452199349007477)) (q:=(1.34363452199349007478))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint85 : IB (Real.exp (9.103113170626)) (8983.215499336234) (8983.215499336235) := by
  apply exp_point32 (p:=(1.32906047998103446592)) (q:=(1.32906047998103446593))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint86 : IB (Real.exp (9.104171140534)) (8992.724500243065) (8992.724500243066) := by
  apply exp_point32 (p:=(1.3291044215197224881)) (q:=(1.32910442151972248811))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint87 : IB (Real.exp (0.693091578613)) (1.999888799197) (1.999888799198) := by
  apply exp_point32 (p:=(1.02189537304718919655)) (q:=(1.02189537304718919656))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint88 : IB (Real.exp (9.104337928131)) (8994.224500240164) (8994.224500240165) := by
  apply exp_point32 (p:=(1.32911134897942042641)) (q:=(1.32911134897942042642))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint89 : IB (Real.exp (9.103113170625)) (8983.21549932725) (8983.215499327251) := by
  apply exp_point32 (p:=(1.32906047998099293278)) (q:=(1.32906047998099293279))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint90 : IB (Real.exp (9.104171140332)) (8992.724498426535) (8992.724498426536) := by
  apply exp_point32 (p:=(1.32910442151133251644)) (q:=(1.32910442151133251645))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint91 : IB (Real.exp (0.693091578411)) (1.999888798793) (1.999888798794) := by
  apply exp_point32 (p:=(1.02189537304073848201)) (q:=(1.02189537304073848202))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint92 : IB (Real.exp (9.104337927929)) (8994.224498423331) (8994.224498423332) := by
  apply exp_point32 (p:=(1.32911134897103041102)) (q:=(1.32911134897103041103))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint93 : IB (Real.exp (9.451239860536)) (12723.931388139455) (12723.931388139456) := by
  apply exp_point32 (p:=(1.34359820882888677423)) (q:=(1.34359820882888677424))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint94 : IB (Real.exp (9.451986913236)) (12733.440386856924) (12733.440386856925) := by
  apply exp_point32 (p:=(1.34362957602845086045)) (q:=(1.34362957602845086046))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint95 : IB (Real.exp (0.693107913002)) (1.999921466426) (1.999921466427) := by
  apply exp_point32 (p:=(1.02189589467346422392)) (q:=(1.02189589467346422393))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint96 : IB (Real.exp (9.452104706355)) (12734.940386858798) (12734.940386858799) := by
  apply exp_point32 (p:=(1.34363452198500838185)) (q:=(1.34363452198500838186))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint97 : IB (Real.exp (9.799366550447)) (18022.325077496465) (18022.325077496466) := by
  apply exp_point32 (p:=(1.35829495644472856285)) (q:=(1.35829495644472856286))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint98 : IB (Real.exp (9.799894034779)) (18031.834079305307) (18031.834079305308) := by
  apply exp_point32 (p:=(1.35831734660763397082)) (q:=(1.35831734660763397083))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint99 : IB (Real.exp (0.693119451538)) (1.999944542725) (1.999944542726) := by
  apply exp_point32 (p:=(1.02189626314798593548)) (q:=(1.02189626314798593549))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint100 : IB (Real.exp (9.799977217533)) (18033.334079309895) (18033.334079309896) := by
  apply exp_point32 (p:=(1.35832087750527620916)) (q:=(1.35832087750527620917))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint101 : IB (Real.exp (9.799366550446)) (18022.325077478443) (18022.325077478444) := by
  apply exp_point32 (p:=(1.35829495644468611613)) (q:=(1.35829495644468611614))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint102 : IB (Real.exp (9.799894034577)) (18031.834075662876) (18031.834075662877) := by
  apply exp_point32 (p:=(1.35831734659905959257)) (q:=(1.35831734659905959258))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint103 : IB (Real.exp (0.693119451337)) (1.999944542323) (1.999944542324) := by
  apply exp_point32 (p:=(1.02189626314156714958)) (q:=(1.02189626314156714959))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint104 : IB (Real.exp (9.799977217331)) (18033.334075667162) (18033.334075667163) := by
  apply exp_point32 (p:=(1.35832087749670180862)) (q:=(1.35832087749670180863))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint105 : IB (Real.exp (10.147493240357)) (25527.031802560463) (25527.031802560464) := by
  apply exp_point32 (p:=(1.37315246223143332259)) (q:=(1.3731524622314333226))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint106 : IB (Real.exp (10.14786567797)) (25536.540799996221) (25536.540799996222) := by
  apply exp_point32 (p:=(1.37316844400022765651)) (q:=(1.37316844400022765652))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint107 : IB (Real.exp (0.693127600482)) (1.999960840227) (1.999960840228) := by
  apply exp_point32 (p:=(1.02189652337850101374)) (q:=(1.02189652337850101375))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint108 : IB (Real.exp (10.147924415602)) (25538.040799985077) (25538.040799985078) := by
  apply exp_point32 (p:=(1.37317096452325148314)) (q:=(1.37317096452325148315))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint109 : IB (Real.exp (10.843746620179)) (51212.894251928908) (51212.894251928909) := by
  apply exp_point32 (p:=(1.40335680126858501193)) (q:=(1.40335680126858501195))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint110 : IB (Real.exp (10.843932278939)) (51222.403257059469) (51222.40325705947) := by
  apply exp_point32 (p:=(1.4033649433385657516)) (q:=(1.40336494333856575161))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint111 : IB (Real.exp (0.693137419259)) (1.999980477493) (1.999980477494) := by
  apply exp_point32 (p:=(1.02189683693398912294)) (q:=(1.02189683693398912295))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint112 : IB (Real.exp (10.843961562572)) (51223.903257080444) (51223.903257080445) := by
  apply exp_point32 (p:=(1.40336622757740229469)) (q:=(1.4033662275774022947))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint113 : IB (Real.exp (10.495619930269)) (36156.786088821138) (36156.786088821139) := by
  apply exp_point32 (p:=(1.38817248461828625838)) (q:=(1.38817248461828625839))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint114 : IB (Real.exp (10.4958828893)) (36166.295092439524) (36166.295092439525) := by
  apply exp_point32 (p:=(1.3881838919305125683)) (q:=(1.38818389193051256831))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint115 : IB (Real.exp (0.693133355538)) (1.999972350147) (1.999972350148) := by
  apply exp_point32 (p:=(1.02189670716200873532)) (q:=(1.02189670716200873533))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint116 : IB (Real.exp (10.495924363521)) (36167.79509246039) (36167.795092460391) := by
  apply exp_point32 (p:=(1.38818569111435108181)) (q:=(1.38818569111435108182))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint117 : IB (Real.exp (10.321556585313)) (30380.510666671041) (30380.510666671042) := by
  apply exp_point32 (p:=(1.38064204819914356988)) (q:=(1.38064204819914356989))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint118 : IB (Real.exp (10.321869533154)) (30390.019669726035) (30390.019669726036) := by
  apply exp_point32 (p:=(1.38065555041979731042)) (q:=(1.38065555041979731043))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint119 : IB (Real.exp (0.693130727756)) (1.999967094662) (1.999967094663) := by
  apply exp_point32 (p:=(1.02189662324570677649)) (q:=(1.0218966232457067765))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint120 : IB (Real.exp (10.321918890246)) (30391.519669740271) (30391.519669740272) := by
  apply exp_point32 (p:=(1.38065767995715906832)) (q:=(1.38065767995715906833))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint121 : IB (Real.exp (10.321556585312)) (30380.510666640661) (30380.510666640662) := by
  apply exp_point32 (p:=(1.38064204819910042481)) (q:=(1.38064204819910042482))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint122 : IB (Real.exp (10.321869532952)) (30390.019663587251) (30390.019663587252) := by
  apply exp_point32 (p:=(1.38065555041108192226)) (q:=(1.38065555041108192227))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint123 : IB (Real.exp (0.693130727554)) (1.999967094258) (1.999967094259) := by
  apply exp_point32 (p:=(1.02189662323925605405)) (q:=(1.02189662323925605406))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint124 : IB (Real.exp (10.321918890044)) (30391.519663601184) (30391.519663601185) := by
  apply exp_point32 (p:=(1.38065767994844366672)) (q:=(1.38065767994844366673))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint125 : IB (Real.exp (10.495619930268)) (36156.786088784981) (36156.786088784982) := by
  apply exp_point32 (p:=(1.38817248461824287799)) (q:=(1.388172484618242878))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint126 : IB (Real.exp (10.495882889098)) (36166.295085133932) (36166.295085133933) := by
  apply exp_point32 (p:=(1.38818389192174965749)) (q:=(1.3881838919217496575))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint127 : IB (Real.exp (0.693133355337)) (1.999972349745) (1.999972349746) := by
  apply exp_point32 (p:=(1.02189670715558994663)) (q:=(1.02189670715558994664))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint128 : IB (Real.exp (10.495924363319)) (36167.795085154496) (36167.795085154497) := by
  apply exp_point32 (p:=(1.38818569110558815963)) (q:=(1.38818569110558815965))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint129 : IB (Real.exp (10.669683275224)) (43031.310257258158) (43031.310257258159) := by
  apply exp_point32 (p:=(1.39574399429944968437)) (q:=(1.39574399429944968438))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint130 : IB (Real.exp (10.669904229543)) (43040.819261600831) (43040.819261600832) := by
  apply exp_point32 (p:=(1.3957536316972143681)) (q:=(1.39575363169721436812))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint131 : IB (Real.exp (0.693135563714)) (1.999976766443) (1.999976766444) := by
  apply exp_point32 (p:=(1.0218967776785043944)) (q:=(1.02189677767850439441))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint132 : IB (Real.exp (10.669939079573)) (43042.319261580693) (43042.319261580694) := by
  apply exp_point32 (p:=(1.39575515176229013088)) (q:=(1.39575515176229013089))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint133 : IB (Real.exp (10.669683275223)) (43031.310257215127) (43031.310257215128) := by
  apply exp_point32 (p:=(1.39574399429940606737)) (q:=(1.39574399429940606738))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint134 : IB (Real.exp (10.669904229341)) (43040.819252906586) (43040.819252906587) := by
  apply exp_point32 (p:=(1.3957536316884036733)) (q:=(1.39575363168840367332))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint135 : IB (Real.exp (0.693135563512)) (1.999976766039) (1.99997676604) := by
  apply exp_point32 (p:=(1.02189677767205367099)) (q:=(1.021896777672053671))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint136 : IB (Real.exp (10.669939079371)) (43042.319252886145) (43042.319252886146) := by
  apply exp_point32 (p:=(1.39575515175347942648)) (q:=(1.3957551517534794265))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint137 : IB (Real.exp (10.843746620178)) (51212.894251877695) (51212.894251877696) := by
  apply exp_point32 (p:=(1.40335680126854115703)) (q:=(1.40335680126854115705))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint138 : IB (Real.exp (10.843932278737)) (51222.403246712543) (51222.403246712544) := by
  apply exp_point32 (p:=(1.40336494332970701039)) (q:=(1.40336494332970701041))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint139 : IB (Real.exp (0.693137419058)) (1.999980477091) (1.999980477092) := by
  apply exp_point32 (p:=(1.02189683692757033343)) (q:=(1.02189683692757033344))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint140 : IB (Real.exp (10.84396156237)) (51223.903246733216) (51223.903246733217) := by
  apply exp_point32 (p:=(1.40336622756854354538)) (q:=(1.40336622756854354539))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint141 : IB (Real.exp (11.19187331009)) (72538.541761397705) (72538.541761397706) := by
  apply exp_point32 (p:=(1.41870720929063536982)) (q:=(1.41870720929063536984))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint142 : IB (Real.exp (11.192004390532)) (72548.050768722651) (72548.050768722652) := by
  apply exp_point32 (p:=(1.41871302070153984788)) (q:=(1.4187130207015398479))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint143 : IB (Real.exp (0.693140288653)) (1.999986216233) (1.999986216234) := by
  apply exp_point32 (p:=(1.02189692856601362236)) (q:=(1.02189692856601362237))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint144 : IB (Real.exp (11.19202506627)) (72549.550768719506) (72549.550768719507) := by
  apply exp_point32 (p:=(1.41871393735617076876)) (q:=(1.41871393735617076877))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint145 : IB (Real.exp (11.017809965134)) (60950.050602209303) (60950.050602209304) := by
  apply exp_point32 (p:=(1.41101113077350485064)) (q:=(1.41101113077350485066))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint146 : IB (Real.exp (11.017965966062)) (60959.559608352502) (60959.559608352503) := by
  apply exp_point32 (p:=(1.4110180095104537017)) (q:=(1.41101800951045370171))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint147 : IB (Real.exp (0.693138978468)) (1.999983595883) (1.999983595884) := by
  apply exp_point32 (p:=(1.0218968867262011241)) (q:=(1.02189688672620112411))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint148 : IB (Real.exp (11.017990572236)) (60961.059608337743) (60961.059608337744) := by
  apply exp_point32 (p:=(1.41101909450320394877)) (q:=(1.41101909450320394879))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint149 : IB (Real.exp (11.017809965133)) (60950.050602148353) (60950.050602148354) := by
  apply exp_point32 (p:=(1.41101113077346075654)) (q:=(1.41101113077346075656))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint150 : IB (Real.exp (11.01796596586)) (60959.559596038671) (60959.559596038672) := by
  apply exp_point32 (p:=(1.41101800950154665052)) (q:=(1.41101800950154665053))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint151 : IB (Real.exp (0.693138978267)) (1.999983595481) (1.999983595482) := by
  apply exp_point32 (p:=(1.02189688671978233428)) (q:=(1.02189688671978233429))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint152 : IB (Real.exp (11.017990572034)) (60961.059596023609) (60961.05959602361) := by
  apply exp_point32 (p:=(1.41101909449429689074)) (q:=(1.41101909449429689075))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint153 : IB (Real.exp (11.191873310089)) (72538.541761325167) (72538.541761325168) := by
  apply exp_point32 (p:=(1.41870720929059103522)) (q:=(1.41870720929059103524))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint154 : IB (Real.exp (11.19200439033)) (72548.050754067945) (72548.050754067946) := by
  apply exp_point32 (p:=(1.41871302069258422194)) (q:=(1.41871302069258422195))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint155 : IB (Real.exp (0.693140288452)) (1.999986215831) (1.999986215832) := by
  apply exp_point32 (p:=(1.02189692855959483228)) (q:=(1.02189692855959483229))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint156 : IB (Real.exp (11.192025066068)) (72549.550754064496) (72549.550754064497) := by
  apply exp_point32 (p:=(1.41871393734721513703)) (q:=(1.41871393734721513705))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint157 : IB (Real.exp (11.365936655045)) (86330.363779452664) (86330.363779452665) := by
  apply exp_point32 (p:=(1.42644526453154018756)) (q:=(1.42644526453154018758))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint158 : IB (Real.exp (11.366046795726)) (86339.872788165045) (86339.872788165046) := by
  apply exp_point32 (p:=(1.42645017421664089394)) (q:=(1.42645017421664089395))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint159 : IB (Real.exp (0.693141389577)) (1.999988418067) (1.999988418068) := by
  apply exp_point32 (p:=(1.0218969637232284204)) (q:=(1.02189696372322842041))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint160 : IB (Real.exp (11.366064168776)) (86341.372788121737) (86341.372788121738) := by
  apply exp_point32 (p:=(1.42645094864779484048)) (q:=(1.4264509486477948405))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint161 : IB (Real.exp (11.278904982567)) (79134.560706976952) (79134.560706976953) := by
  apply exp_point32 (p:=(1.42257097554017327774)) (q:=(1.42257097554017327776))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint162 : IB (Real.exp (11.279025137865)) (79144.069714968202) (79144.069714968203) := by
  apply exp_point32 (p:=(1.4225763170951857792)) (q:=(1.42257631709518577921))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint163 : IB (Real.exp (0.693140863048)) (1.999987365016) (1.999987365017) := by
  apply exp_point32 (p:=(1.02189694690890398335)) (q:=(1.02189694690890398336))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint164 : IB (Real.exp (11.279044090463)) (79145.569714919997) (79145.569714919998) := by
  apply exp_point32 (p:=(1.42257715964284348102)) (q:=(1.42257715964284348104))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint165 : IB (Real.exp (11.278904982566)) (79134.560706897818) (79134.560706897819) := by
  apply exp_point32 (p:=(1.4225709755401288224)) (q:=(1.42257097554012882242))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint166 : IB (Real.exp (11.279025137663)) (79144.0696989811) (79144.069698981101) := by
  apply exp_point32 (p:=(1.4225763170862057662)) (q:=(1.42257631708620576621))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint167 : IB (Real.exp (0.693140862846)) (1.999987364612) (1.999987364613) := by
  apply exp_point32 (p:=(1.02189694690245325887)) (q:=(1.02189694690245325888))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint168 : IB (Real.exp (11.279044090261)) (79145.569698932592) (79145.569698932593) := by
  apply exp_point32 (p:=(1.4225771596338634627)) (q:=(1.42257715963386346272))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint169 : IB (Real.exp (11.365936655044)) (86330.363779366333) (86330.363779366334) := by
  apply exp_point32 (p:=(1.42644526453149561114)) (q:=(1.42644526453149561116))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint170 : IB (Real.exp (11.366046795524)) (86339.872770724391) (86339.872770724392) := by
  apply exp_point32 (p:=(1.42645017420763642721)) (q:=(1.42645017420763642723))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint171 : IB (Real.exp (0.693141389375)) (1.999988417663) (1.999988417664) := by
  apply exp_point32 (p:=(1.02189696371677769582)) (q:=(1.02189696371677769583))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint172 : IB (Real.exp (11.366064168574)) (86341.372770680779) (86341.372770680781) := by
  apply exp_point32 (p:=(1.42645094863879036887)) (q:=(1.42645094863879036888))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint173 : IB (Real.exp (11.452968327522)) (94180.490088044258) (94180.490088044259) := by
  apply exp_point32 (p:=(1.43033010492271991967)) (q:=(1.43033010492271991969))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint174 : IB (Real.exp (11.453069288235)) (94189.999097484346) (94189.999097484347) := by
  apply exp_point32 (p:=(1.43033461765318937235)) (q:=(1.43033461765318937236))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint175 : IB (Real.exp (0.693141872227)) (1.999989383362) (1.999989383363) := by
  apply exp_point32 (p:=(1.02189697913630883479)) (q:=(1.0218969791363088348))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint176 : IB (Real.exp (11.453085213366)) (94191.49909750268) (94191.499097502681) := by
  apply exp_point32 (p:=(1.43033532947418399368)) (q:=(1.4303353294741839937))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint177 : IB (Real.exp (11.452968327521)) (94180.490087950077) (94180.490087950078) := by
  apply exp_point32 (p:=(1.43033010492267522185)) (q:=(1.43033010492267522187))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint178 : IB (Real.exp (11.453069288033)) (94189.999078457966) (94189.999078457967) := by
  apply exp_point32 (p:=(1.43033461764416038507)) (q:=(1.43033461764416038509))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint179 : IB (Real.exp (0.693141872026)) (1.99998938296) (1.999989382961) := by
  apply exp_point32 (p:=(1.02189697912989004439)) (q:=(1.0218969791298900444))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint180 : IB (Real.exp (11.453085213164)) (94191.499078475997) (94191.499078475998) := by
  apply exp_point32 (p:=(1.43033532946515500192)) (q:=(1.43033532946515500193))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint181 : IB (Real.exp (11.51292546487)) (99999.999989977157) (99999.999989977158) := by
  apply exp_point32 (p:=(1.43301257023247434824)) (q:=(1.43301257023247434825))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint182 : IB (Real.exp (11.512925465071)) (100000.000010077157) (100000.000010077158) := by
  apply exp_point32 (p:=(1.43301257024147545844)) (q:=(1.43301257024147545846))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint183 : IB (Real.exp (0.693142180447)) (1.999989999799) (1.9999899998) := by
  apply exp_point32 (p:=(1.02189698897909284812)) (q:=(1.02189698897909284813))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint184 : IB (Real.exp (0.693142180648)) (1.999990000201) (1.999990000202) := by
  apply exp_point32 (p:=(1.02189698898551163858)) (q:=(1.02189698898551163859))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint185 : IB (Real.exp (10.963)) (57699.28149544338) (57699.281495443381) := by
  apply exp_point32 (p:=(1.40859640338511869701)) (q:=(1.40859640338511869702))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint186 : IB (Real.exp (18.464)) (104427123.154394457786) (104427123.154394486574) := by
  apply exp_point32 (p:=(1.78068834459961284872)) (q:=(1.78068834459961286406))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint187 : IB (Real.exp (10.963164789066)) (57708.790489617501) (57708.790489617502) := by
  apply exp_point32 (p:=(1.40860365719397364929)) (q:=(1.4086036571939736493))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint188 : IB (Real.exp (18.464000091159)) (104427132.673867011305) (104427132.673867040094) := by
  apply exp_point32 (p:=(1.78068834967229313111)) (q:=(1.78068834967229314645))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint189 : IB (Real.exp (14.7135)) (2454662.904482963956) (2454662.904482963978) := by
  apply exp_point32 (p:=(1.5837522526433279012)) (q:=(1.58375225264332790161))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint190 : IB (Real.exp (14.713503873945)) (2454672.413730468602) (2454672.413730468624) := by
  apply exp_point32 (p:=(1.58375244437362451815)) (q:=(1.58375244437362451857))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint191 : IB (Real.exp (12.83825)) (376340.651407983276) (376340.651407983277) := by
  apply exp_point32 (p:=(1.49360896051358487019)) (q:=(1.49360896051358487024))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint192 : IB (Real.exp (12.838275266783)) (376350.16044568737) (376350.160445687372) := by
  apply exp_point32 (p:=(1.49361013984822209352)) (q:=(1.49361013984822209357))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint193 : IB (Real.exp (11.900625)) (147358.695650333975) (147358.695650333976) := by
  apply exp_point32 (p:=(1.45047999291380141998)) (q:=(1.45047999291380142))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint194 : IB (Real.exp (11.900689527634)) (147368.20466510743) (147368.204665107431) := by
  apply exp_point32 (p:=(1.45048291779306625754)) (q:=(1.45048291779306625757))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint195 : IB (Real.exp (11.4318125)) (92208.952174558344) (92208.952174558345) := by
  apply exp_point32 (p:=(1.42938479815634429957)) (q:=(1.42938479815634429959))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint196 : IB (Real.exp (11.431915619261)) (92218.461183836747) (92218.461183836748) := by
  apply exp_point32 (p:=(1.42938940432326813249)) (q:=(1.42938940432326813251))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint197 : IB (Real.exp (11.43191561906)) (92218.461165300837) (92218.461165300838) := by
  apply exp_point32 (p:=(1.4293894043142897803)) (q:=(1.42938940431428978031))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint198 : IB (Real.exp (11.900689527433)) (147368.204635486421) (147368.204635486422) := by
  apply exp_point32 (p:=(1.45048291778395541172)) (q:=(1.45048291778395541174))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint199 : IB (Real.exp (12.3694375)) (235493.243027644935) (235493.243027644936) := by
  apply exp_point32 (p:=(1.47188651548335576408)) (q:=(1.47188651548335576411))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint200 : IB (Real.exp (12.369477878363)) (235502.752051274064) (235502.752051274066) := by
  apply exp_point32 (p:=(1.471888372746028064)) (q:=(1.47188837274602806403))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint201 : IB (Real.exp (12.369477878162)) (235502.752003938011) (235502.752003938012) := by
  apply exp_point32 (p:=(1.47188837273678276516)) (q:=(1.47188837273678276519))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint202 : IB (Real.exp (12.838275266582)) (376350.160370040988) (376350.160370040989) := by
  apply exp_point32 (p:=(1.49361013983884035483)) (q:=(1.49361013983884035488))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint203 : IB (Real.exp (13.775875)) (961139.655024248227) (961139.655024248231) := by
  apply exp_point32 (p:=(1.53802033659560218208)) (q:=(1.53802033659560218223))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint204 : IB (Real.exp (13.775884893515)) (961149.164120881422) (961149.164120881426) := by
  apply exp_point32 (p:=(1.5380208121090278903)) (q:=(1.53802081210902789045))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint205 : IB (Real.exp (13.3070625)) (601428.23667156658) (601428.236671566582) := by
  apply exp_point32 (p:=(1.51565199046196330019)) (q:=(1.51565199046196330028))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint206 : IB (Real.exp (13.307078310673)) (601437.745731921685) (601437.745731921687) := by
  apply exp_point32 (p:=(1.51565273932083589313)) (q:=(1.51565273932083589322))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint207 : IB (Real.exp (13.307078310472)) (601437.745611032698) (601437.7456110327) := by
  apply exp_point32 (p:=(1.51565273931131569936)) (q:=(1.51565273931131569946))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint208 : IB (Real.exp (13.775884893314)) (961149.16392769044) (961149.163927690444) := by
  apply exp_point32 (p:=(1.53802081209936719708)) (q:=(1.53802081209936719723))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint209 : IB (Real.exp (14.2446875)) (1535992.792045449397) (1535992.792045449406) := by
  apply exp_point32 (p:=(1.5607188000067579004)) (q:=(1.56071880000675790065))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint210 : IB (Real.exp (14.244693690866)) (1536002.301200436838) (1536002.301200436847) := by
  apply exp_point32 (p:=(1.56071910195056693694)) (q:=(1.56071910195056693719))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint211 : IB (Real.exp (14.244693690665)) (1536002.300891700375) (1536002.300891700384) := by
  apply exp_point32 (p:=(1.56071910194076367008)) (q:=(1.56071910194076367033))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint212 : IB (Real.exp (14.47909375)) (1941737.50238985189) (1941737.502389851904) := by
  apply exp_point32 (p:=(1.57219334537883551938)) (q:=(1.5721933453788355197))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint213 : IB (Real.exp (14.479098647249)) (1941747.011585178161) (1941747.011585178175) := by
  apply exp_point32 (p:=(1.57219358598580044498)) (q:=(1.5721935859858004453))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint214 : IB (Real.exp (14.479098647048)) (1941747.011194887012) (1941747.011194887025) := by
  apply exp_point32 (p:=(1.57219358597592510402)) (q:=(1.57219358597592510434))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint215 : IB (Real.exp (14.713503873744)) (2454672.413237079447) (2454672.413237079469) := by
  apply exp_point32 (p:=(1.58375244436367657311)) (q:=(1.58375244436367657353))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint216 : IB (Real.exp (16.58875)) (16010414.90496002486) (16010414.904960025706) := by
  apply exp_point32 (p:=(1.67933593334250887113)) (q:=(1.6793359333425088739))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint217 : IB (Real.exp (16.588750594026)) (16010424.415565573966) (16010424.415565574812) := by
  apply exp_point32 (p:=(1.67933596451654688359)) (q:=(1.67933596451654688636))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint218 : IB (Real.exp (15.651125)) (6268984.890122683383) (6268984.890122683519) := by
  apply exp_point32 (p:=(1.63084397395216320395)) (q:=(1.63084397395216320505))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint219 : IB (Real.exp (15.651126516932)) (6268994.399753683456) (6268994.399753683593) := by
  apply exp_point32 (p:=(1.63084405126089663305)) (q:=(1.63084405126089663415))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint220 : IB (Real.exp (15.1823125)) (3922785.318947286044) (3922785.318947286098) := by
  apply exp_point32 (p:=(1.60712563835455479479)) (q:=(1.60712563835455479547))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint221 : IB (Real.exp (15.18231492414)) (3922794.828339615162) (3922794.828339615216) := by
  apply exp_point32 (p:=(1.60712576010135768625)) (q:=(1.60712576010135768693))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint222 : IB (Real.exp (14.94790625)) (3103081.630358807578) (3103081.630358807612) := by
  apply exp_point32 (p:=(1.59539614203647631067)) (q:=(1.5953961420364763112))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint223 : IB (Real.exp (14.947909314469)) (3103091.139670838771) (3103091.139670838805) := by
  apply exp_point32 (p:=(1.59539629481904675096)) (q:=(1.59539629481904675149))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint224 : IB (Real.exp (14.947909314268)) (3103091.139047117452) (3103091.139047117486) := by
  apply exp_point32 (p:=(1.59539629480902566798)) (q:=(1.59539629480902566851))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint225 : IB (Real.exp (15.182314923939)) (3922794.827551133402) (3922794.827551133455) := by
  apply exp_point32 (p:=(1.60712576009126292757)) (q:=(1.60712576009126292824))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint226 : IB (Real.exp (15.41671875)) (4959020.255219333898) (4959020.255219333984) := by
  apply exp_point32 (p:=(1.618941370987395955)) (q:=(1.61894137098739595587))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint227 : IB (Real.exp (15.416720667615)) (4959029.764720078389) (4959029.764720078475) := by
  apply exp_point32 (p:=(1.61894146800321939705)) (q:=(1.61894146800321939792))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint228 : IB (Real.exp (15.416720667414)) (4959029.763723313407) (4959029.763723313492) := by
  apply exp_point32 (p:=(1.61894146799305042096)) (q:=(1.61894146799305042182))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint229 : IB (Real.exp (15.651126516731)) (6268994.398493615583) (6268994.398493615719) := by
  apply exp_point32 (p:=(1.63084405125065289386)) (q:=(1.63084405125065289496))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint230 : IB (Real.exp (16.1199375)) (10018435.462874899131) (10018435.462874899473) := by
  apply exp_point32 (p:=(1.65491235028715711755)) (q:=(1.65491235028715711931))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint231 : IB (Real.exp (16.11993844925)) (10018444.972879275951) (10018444.972879276291) := by
  apply exp_point32 (p:=(1.65491239937858123662)) (q:=(1.65491239937858123837))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint232 : IB (Real.exp (15.88553125)) (7924987.100269122473) (7924987.100269122688) := by
  apply exp_point32 (p:=(1.64283408592737131894)) (q:=(1.64283408592737132033))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint233 : IB (Real.exp (15.885532449976)) (7924996.610069148871) (7924996.610069149087) := by
  apply exp_point32 (p:=(1.64283414753241857073)) (q:=(1.64283414753241857212))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint234 : IB (Real.exp (15.885532449775)) (7924996.608476224552) (7924996.608476224768) := by
  apply exp_point32 (p:=(1.64283414752209951874)) (q:=(1.64283414752209952013))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint235 : IB (Real.exp (16.119938449049)) (10018444.970865568512) (10018444.970865568852) := by
  apply exp_point32 (p:=(1.65491239936818631811)) (q:=(1.65491239936818631986))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint236 : IB (Real.exp (16.35434375)) (12664884.857715539892) (12664884.85771554043) := by
  apply exp_point32 (p:=(1.66707941513580209434)) (q:=(1.66707941513580209655))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint237 : IB (Real.exp (16.354344500916)) (12664894.367983788414) (12664894.367983788953) := by
  apply exp_point32 (p:=(1.66707945425569649384)) (q:=(1.66707945425569649605))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint238 : IB (Real.exp (16.354344500715)) (12664894.365438144647) (12664894.365438145185) := by
  apply exp_point32 (p:=(1.66707945424522515102)) (q:=(1.66707945424522515323))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint239 : IB (Real.exp (16.588750593825)) (16010424.412347478658) (16010424.412347479507) := by
  apply exp_point32 (p:=(1.67933596450599855456)) (q:=(1.67933596450599855734))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint240 : IB (Real.exp (17.526375)) (40889137.543279306602) (40889137.54327931165) := by
  apply exp_point32 (p:=(1.72926976587527196523)) (q:=(1.7292697658752719719))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint241 : IB (Real.exp (17.526375232656)) (40889147.056383597511) (40889147.056383602559) := by
  apply exp_point32 (p:=(1.72926977844792784373)) (q:=(1.7292697784479278504))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint242 : IB (Real.exp (17.0575625)) (25586169.25555444599) (25586169.255554448071) := by
  apply exp_point32 (p:=(1.70411996534197428667)) (q:=(1.704119965341974291))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint243 : IB (Real.exp (17.057562871747)) (25586178.767137876187) (25586178.767137878264) := by
  apply exp_point32 (p:=(1.70411998513889580029)) (q:=(1.70411998513889580461))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint244 : IB (Real.exp (16.82315625)) (20239693.318080658272) (20239693.318080659602) := by
  apply exp_point32 (p:=(1.69168256257643332682)) (q:=(1.69168256257643333029))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint245 : IB (Real.exp (16.82315671992)) (20239702.829119577018) (20239702.829119578348) := by
  apply exp_point32 (p:=(1.69168258741879194066)) (q:=(1.69168258741879194413))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint246 : IB (Real.exp (16.823156719719)) (20239702.825051396751) (20239702.82505139808) := by
  apply exp_point32 (p:=(1.69168258740816605941)) (q:=(1.69168258740816606288))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint247 : IB (Real.exp (17.057562871546)) (25586178.761995054254) (25586178.761995056335) := by
  apply exp_point32 (p:=(1.70411998512819179663)) (q:=(1.70411998512819180096))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint248 : IB (Real.exp (17.29196875)) (32344959.327474660608) (32344959.327474663853) := by
  apply exp_point32 (p:=(1.71664880901432266446)) (q:=(1.71664880901432266984))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint249 : IB (Real.exp (17.291969044088)) (32344968.839740458029) (32344968.839740461274) := by
  apply exp_point32 (p:=(1.716648824790754454)) (q:=(1.71664882479075445938))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint250 : IB (Real.exp (17.291969043887)) (32344968.833239119293) (32344968.833239122538) := by
  apply exp_point32 (p:=(1.71664882477997175357)) (q:=(1.71664882477997175895))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint251 : IB (Real.exp (17.526375232455)) (40889147.048164878958) (40889147.048164884006) := by
  apply exp_point32 (p:=(1.72926977843706586794)) (q:=(1.72926977843706587461))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint252 : IB (Real.exp (17.9951875)) (65344739.665171230324) (65344739.665171242443) := by
  apply exp_point32 (p:=(1.75479073303986823839)) (q:=(1.75479073303986824856))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint253 : IB (Real.exp (17.995187645621)) (65344749.180738257939) (65344749.180738270047) := by
  apply exp_point32 (p:=(1.75479074102531767331)) (q:=(1.75479074102531768347))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint254 : IB (Real.exp (17.76078125)) (51690328.378710900156) (51690328.378710907991) := by
  apply exp_point32 (p:=(1.74198351314929207003)) (q:=(1.74198351314929207828))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint255 : IB (Real.exp (17.760781434061)) (51690337.892885307467) (51690337.892885315302) := by
  apply exp_point32 (p:=(1.74198352316901795553)) (q:=(1.74198352316901796378))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint256 : IB (Real.exp (17.76078143386)) (51690337.882495549547) (51690337.882495557382) := by
  apply exp_point32 (p:=(1.74198352315807612152)) (q:=(1.74198352315807612977))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint257 : IB (Real.exp (17.99518764542)) (65344749.167603963346) (65344749.167603975466) := by
  apply exp_point32 (p:=(1.75479074101429539396)) (q:=(1.75479074101429540413))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint258 : IB (Real.exp (18.22959375)) (82606072.273814596312) (82606072.27381461502) := by
  apply exp_point32 (p:=(1.7676921127661072784)) (q:=(1.76769211276610729091))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint259 : IB (Real.exp (18.229593865213)) (82606081.791108549459) (82606081.791108568152) := by
  apply exp_point32 (p:=(1.76769211913051702074)) (q:=(1.76769211913051703324))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint260 : IB (Real.exp (18.229593865012)) (82606081.77450472701) (82606081.774504745719) := by
  apply exp_point32 (p:=(1.76769211911941370461)) (q:=(1.76769211911941371712))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint261 : IB (Real.exp (2.397962909358)) (11.000744027317) (11.000744027318) := by
  apply exp_point32 (p:=(1.07781553595248254778)) (q:=(1.07781553595248254779))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem expPoint262 : IB (Real.exp (10.963164789267)) (57708.790501216968) (57708.790501216969) := by
  apply exp_point32 (p:=(1.40860365720282144101)) (q:=(1.40860365720282144102))
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem lowCell0 {L : ℝ} (hl : (0.69314718)≤L) (hu : L≤(5.519860385)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (0.69314718) (5.519860385) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(0.480453013141)) (u:=(30.468858669893)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(0.025488823988)) (u:=(1.616423155916)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-0.844538638905)) (u:=(-0.10605151854)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(-0.819049814917)) (u:=(1.510371637376)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(0.873950185083)) (u:=(3.203371637376)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(12.819950185083)) (u:=(15.149371637376)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(0.39994592286)) (u:=(3.184959442145)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(1.491744026209)) (u:=(24.166308252343)) h34 expPoint4.1 expPoint20.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(11.000744026209)) (u:=(33.675308252343)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(2.397962909157)) (u:=(3.516764876099)) h37 (by norm_num) (expPoint6.2.trans (by norm_num)) ((show (33.675308252343 : ℝ) ≤ (33.675308255712 : ℝ) from by norm_num).trans expPoint21.1)
  have h39 := ib_mul (l:=(-2.946616637992)) (u:=(-2.009198127442)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(5.750226113692)) (u:=(12.367635193764)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(2.875113056846)) (u:=(6.183817596882)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(-0.071503581146)) (u:=(4.17461946944)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.044543022108)) (u:=(0.136354413524)) (i:=(0.029695348072)) (j:=(0.090902942349)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(-0.20785799467)) (u:=(4.130076447332)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.029695348072)) (u:=(0.090902942349)) (i:=(0.029695348072)) (j:=(0.090902942349)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.909097057651)) (u:=(1.970304651928)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.646630385494)) (u:=(0.678188176543)) h47 (by norm_num) (expPoint8.2.trans (by norm_num)) ((show (1.970304651928 : ℝ) ≤ (1.970304652126 : ℝ) from by norm_num).trans expPoint22.1)
  have h49 := ib_mul (l:=(2.586521541976)) (u:=(2.712752706172)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(2.378663547306)) (u:=(6.842829153504)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(7.32538532096)) (u:=(11.789550928315)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(2.331742567761)) (u:=(3.752730614153)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(7.662634059523)) (u:=(9.083622106078)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(12.500744026209)) (u:=(35.175308252343)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(2.525788164533)) (u:=(3.560344366455)) h66 (by norm_num) (expPoint14.2.trans (by norm_num)) ((show (35.175308252343 : ℝ) ≤ (35.175308255864 : ℝ) from by norm_num).trans expPoint23.1)
  have h68 := ib_add (l:=(1.687911098023)) (u:=(2.722467300146)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(10.500744026209)) (u:=(33.175308252343)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.060285800052)) (u:=(0.19046269436)) (i:=(0.030142900026)) (j:=(0.09523134718)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(1.748196898075)) (u:=(2.912929994506)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(0.874098449037)) (u:=(1.456464997253)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(8.53673250856)) (u:=(10.540087103331)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(2.279863081752)) (u:=(6.612639128816)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (2.279863081752) (6.612639128816) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(2.279863081752 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell1 {L : ℝ} (hl : (5.519860385)≤L) (hu : L≤(7.9332169875)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (5.519860385) (7.9332169875) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(30.468858669892)) (u:=(62.935931770759)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(1.616423155884)) (u:=(3.338854879848)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-1.213782199088)) (u:=(-0.844538638905)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(0.402640956796)) (u:=(2.494316240943)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(2.095640956796)) (u:=(4.187316240943)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(14.041640956796)) (u:=(16.133316240943)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(3.184959442145)) (u:=(4.577466201788)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(24.166308252342)) (u:=(97.267625172861)) h34 expPoint20.1 expPoint27.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(33.675308252342)) (u:=(106.776625172861)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(3.516764875898)) (u:=(4.670739037249)) h37 (by norm_num) (expPoint24.2.trans (by norm_num)) ((show (106.776625172861 : ℝ) ≤ (106.776625183547 : ℝ) from by norm_num).trans expPoint28.1)
  have h39 := ib_mul (l:=(-3.913505122964)) (u:=(-2.946616637115)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(12.367635192349)) (u:=(21.815803154082)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(6.183817596174)) (u:=(10.907901577041)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(2.27031247321)) (u:=(7.961284939926)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.014048018445)) (u:=(0.04454302211)) (i:=(0.00936534563)) (j:=(0.029695348073)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(2.2257694511)) (u:=(7.947236921481)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.00936534563)) (u:=(0.029695348073)) (i:=(0.00936534563)) (j:=(0.029695348073)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.970304651927)) (u:=(1.99063465437)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.678188176341)) (u:=(0.688453509786)) h47 (by norm_num) (expPoint25.2.trans (by norm_num)) ((show (1.99063465437 : ℝ) ≤ (1.990634654569 : ℝ) from by norm_num).trans expPoint29.1)
  have h49 := ib_mul (l:=(2.712752705364)) (u:=(2.753814039144)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(4.938522156464)) (u:=(10.701050960625)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(9.885243930118)) (u:=(15.647772735436)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(3.146570870287)) (u:=(4.98084075845)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(8.477462362049)) (u:=(10.311732250375)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(35.175308252342)) (u:=(108.276625172861)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(3.560344366254)) (u:=(4.684689296766)) h66 (by norm_num) (expPoint26.2.trans (by norm_num)) ((show (108.276625172861 : ℝ) ≤ (108.276625183708 : ℝ) from by norm_num).trans expPoint30.1)
  have h68 := ib_add (l:=(2.722467299744)) (u:=(3.846812230457)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(33.175308252342)) (u:=(106.276625172861)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.018818813606)) (u:=(0.060285800054)) (i:=(0.009409406803)) (j:=(0.030142900027)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(2.74128611335)) (u:=(3.907098030511)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(1.370643056675)) (u:=(1.953549015256)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(9.848105418724)) (u:=(12.265281265631)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(1.776359691165)) (u:=(6.285210822219)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (1.776359691165) (6.285210822219) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(1.776359691165 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell2 {L : ℝ} (hl : (7.9332169875)≤L) (hu : L≤(10.34657359)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (7.9332169875) (10.34657359) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(62.935931770758)) (u:=(107.051585053286)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(3.338854879784)) (u:=(5.67926297576)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-1.58302575927)) (u:=(-1.213782199087)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(1.755829120514)) (u:=(4.465480776673)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(3.448829120514)) (u:=(6.158480776673)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(15.394829120514)) (u:=(18.104480776673)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(4.577466201787)) (u:=(5.96997296143)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(97.267625172763)) (u:=(391.495085139515)) h34 expPoint31.1 expPoint16.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(106.776625172763)) (u:=(401.004085139515)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(4.670739037047)) (u:=(5.993971614736)) h37 (by norm_num) (expPoint32.2.trans (by norm_num)) ((show (401.004085139515 : ℝ) ≤ (401.00408518001 : ℝ) from by norm_num).trans expPoint17.1)
  have h39 := ib_mul (l:=(-5.0222113533)) (u:=(-3.913505121855)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(21.815803152194)) (u:=(35.927695718261)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(10.907901576097)) (u:=(17.963847859131)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(5.885690222797)) (u:=(14.050342737276)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.003740610271)) (u:=(0.014048018447)) (i:=(0.002493740181)) (j:=(0.009365345631)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(5.87164220435)) (u:=(14.046602127005)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.002493740181)) (u:=(0.009365345631)) (i:=(0.002493740181)) (j:=(0.009365345631)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.990634654369)) (u:=(1.997506259819)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.688453509585)) (u:=(0.691899532581)) h47 (by norm_num) (expPoint33.2.trans (by norm_num)) ((show (1.997506259819 : ℝ) ≤ (1.99750626002 : ℝ) from by norm_num).trans expPoint18.1)
  have h49 := ib_mul (l:=(2.75381403834)) (u:=(2.767598130324)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(8.62545624269)) (u:=(16.814200257329)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(13.572178016344)) (u:=(21.76092203214)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(4.320158439637)) (u:=(6.92671661531)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(9.651049931399)) (u:=(12.257608107235)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(108.276625172763)) (u:=(402.504085139515)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(4.684689296564)) (u:=(5.997705246323)) h66 (by norm_num) (expPoint34.2.trans (by norm_num)) ((show (402.504085139515 : ℝ) ≤ (402.504085180144 : ℝ) from by norm_num).trans expPoint19.1)
  have h68 := ib_add (l:=(3.846812230054)) (u:=(5.159828180014)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(106.276625172763)) (u:=(400.504085139515)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.004993706866)) (u:=(0.018818813608)) (i:=(0.002496853433)) (j:=(0.009409406804)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(3.85180593692)) (u:=(5.178646993622)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(1.92590296846)) (u:=(2.589323496811)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(11.576952899859)) (u:=(14.846931604046)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.547897516468)) (u:=(6.527527876814)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.547897516468) (6.527527876814) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.547897516468 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell3 {L : ℝ} (hl : (10.34657359)≤L) (hu : L≤(11.55325189125)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (10.34657359) (11.55325189125) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(107.051585053285)) (u:=(133.477629262672)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(5.679262975652)) (u:=(7.081208163208)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-1.767647539362)) (u:=(-1.58302575927)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(3.91161543629)) (u:=(5.498182403938)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(5.60461543629)) (u:=(7.191182403938)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(17.55061543629)) (u:=(19.137182403938)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(5.96997296143)) (u:=(6.666226341252)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(391.495085139514)) (u:=(785.426075012326)) h34 expPoint16.1 expPoint46.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(401.004085139514)) (u:=(794.935075012326)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(5.993971614535)) (u:=(6.678260444769)) h37 (by norm_num) (expPoint35.2.trans (by norm_num)) ((show (794.935075012326 : ℝ) ≤ (794.935075092402 : ℝ) from by norm_num).trans expPoint47.1)
  have h39 := ib_mul (l:=(-5.595561270853)) (u:=(-5.022211351926)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(35.927695715851)) (u:=(44.599162568167)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(17.963847857925)) (u:=(22.299581284084)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(12.368286587072)) (u:=(17.277369932158)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.001886946552)) (u:=(0.003740610273)) (i:=(0.001257964368)) (j:=(0.002493740182)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(12.364545976799)) (u:=(17.275482985606)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.001257964368)) (u:=(0.002493740182)) (i:=(0.001257964368)) (j:=(0.002493740182)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.997506259818)) (u:=(1.998742035632)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.691899532379)) (u:=(0.692518000584)) h47 (by norm_num) (expPoint36.2.trans (by norm_num)) ((show (1.998742035632 : ℝ) ≤ (1.998742035832 : ℝ) from by norm_num).trans expPoint48.1)
  have h49 := ib_mul (l:=(2.767598129516)) (u:=(2.770072002336)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(15.132144106315)) (u:=(20.045554987942)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(20.078865879969)) (u:=(24.992276762753)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(6.391301512936)) (u:=(7.955288771831)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(11.722193004698)) (u:=(13.286180263756)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(402.504085139514)) (u:=(796.435075012326)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(5.997705246122)) (u:=(6.680145613275)) h66 (by norm_num) (expPoint37.2.trans (by norm_num)) ((show (796.435075012326 : ℝ) ≤ (796.435075092428 : ℝ) from by norm_num).trans expPoint49.1)
  have h68 := ib_add (l:=(5.159828179612)) (u:=(5.842268546966)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(400.504085139514)) (u:=(794.435075012326)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.002517512208)) (u:=(0.004993706868)) (i:=(0.001258756104)) (j:=(0.002496853434)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(5.16234569182)) (u:=(5.847262253834)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(2.58117284591)) (u:=(2.923631126917)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(14.303365850608)) (u:=(16.209811390673)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(1.340804045617)) (u:=(4.83381655333)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (1.340804045617) (4.83381655333) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(1.340804045617 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell4 {L : ℝ} (hl : (11.55325189125)≤L) (hu : L≤(12.7599301925)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (11.55325189125) (12.7599301925) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(133.477629262671)) (u:=(162.815818517474)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(7.081208163073)) (u:=(8.637647443651)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-1.952269319453)) (u:=(-1.767647539361)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(5.12893884362)) (u:=(6.86999990429)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(6.82193884362)) (u:=(8.56299990429)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(18.76793884362)) (u:=(20.50899990429)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(6.666226341251)) (u:=(7.362479721073)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(785.42607501154)) (u:=(1575.739115827755)) h34 expPoint50.1 expPoint42.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(794.93507501154)) (u:=(1585.248115827755)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(6.678260444567)) (u:=(7.368496214115)) h37 (by norm_num) (expPoint51.2.trans (by norm_num)) ((show (1585.248115827755 : ℝ) ≤ (1585.248115986754 : ℝ) from by norm_num).trans expPoint43.1)
  have h39 := ib_mul (l:=(-6.173893992473)) (u:=(-5.595561269341)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(44.599162565468)) (u:=(54.294736457428)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(22.299581282734)) (u:=(27.147368228714)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(16.125687290261)) (u:=(21.551806959373)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000946224117)) (u:=(0.001886946554)) (i:=(0.000630816078)) (j:=(0.001257964369)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(16.123800343707)) (u:=(21.550860735256)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000630816078)) (u:=(0.001257964369)) (i:=(0.000630816078)) (j:=(0.001257964369)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.998742035631)) (u:=(1.999369183922)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.692518000383)) (u:=(0.69283172287)) h47 (by norm_num) (expPoint52.2.trans (by norm_num)) ((show (1.999369183922 : ℝ) ≤ (1.999369184123 : ℝ) from by norm_num).trans expPoint44.1)
  have h49 := ib_mul (l:=(2.770072001532)) (u:=(2.77132689148)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(18.893872345239)) (u:=(24.322187626736)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(23.840594118893)) (u:=(29.268909401547)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(7.588696800519)) (u:=(9.316583220337)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(12.919588292281)) (u:=(14.647474712262)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(796.43507501154)) (u:=(1586.748115827755)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(6.680145613073)) (u:=(7.369441990845)) h66 (by norm_num) (expPoint53.2.trans (by norm_num)) ((show (1586.748115827755 : ℝ) ≤ (1586.748115986867 : ℝ) from by norm_num).trans expPoint45.1)
  have h68 := ib_add (l:=(5.842268546563)) (u:=(6.531564924536)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(794.43507501154)) (u:=(1584.748115827755)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.00126203021)) (u:=(0.00251751221)) (i:=(0.000631015105)) (j:=(0.001258756105)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(5.843530576773)) (u:=(6.534082436746)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(2.921765288386)) (u:=(3.267041218373)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(15.841353580667)) (u:=(17.914515930635)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.853422912985)) (u:=(4.667646323623)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.853422912985) (4.667646323623) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.853422912985 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell5 {L : ℝ} (hl : (12.7599301925)≤L) (hu : L≤(13.96660849375)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (12.7599301925) (13.96660849375) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(162.815818517473)) (u:=(195.06615281769)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(8.637647443487)) (u:=(10.348580817089)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-2.136891099544)) (u:=(-1.952269319452)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(6.500756343943)) (u:=(8.396311497637)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(8.193756343943)) (u:=(10.089311497637)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(20.139756343943)) (u:=(22.035311497637)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(7.362479721072)) (u:=(8.058733100894)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(1575.739115826178)) (u:=(3161.282570241469)) h34 expPoint54.1 expPoint58.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(1585.248115826178)) (u:=(3170.791570241469)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(7.368496213913)) (u:=(8.061736542501)) h37 (by norm_num) (expPoint55.2.trans (by norm_num)) ((show (3170.791570241469 : ℝ) ≤ (3170.791570559892 : ℝ) from by norm_num).trans expPoint59.1)
  have h39 := ib_mul (l:=(-6.754744165208)) (u:=(-6.173893990822)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(54.29473645445)) (u:=(64.991596080696)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(27.147368227225)) (u:=(32.495798040348)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(20.392624062017)) (u:=(26.321904049526)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000473067991)) (u:=(0.000946224119)) (i:=(0.000315378661)) (j:=(0.000630816079)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(20.391677837898)) (u:=(26.321430981535)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000315378661)) (u:=(0.000630816079)) (i:=(0.000315378661)) (j:=(0.000630816079)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999369183921)) (u:=(1.999684621339)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.692831722668)) (u:=(0.692989478896)) h47 (by norm_num) (expPoint56.2.trans (by norm_num)) ((show (1.999684621339 : ℝ) ≤ (1.99968462154 : ℝ) from by norm_num).trans expPoint60.1)
  have h49 := ib_mul (l:=(2.771326890672)) (u:=(2.771957915584)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(23.16300472857)) (u:=(29.093388897119)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(28.109726502224)) (u:=(34.04011067193)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(8.947603843558)) (u:=(10.835303753673)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(14.27849533532)) (u:=(16.166195245598)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(1586.748115826178)) (u:=(3172.291570241469)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(7.369441990643)) (u:=(8.062209498631)) h66 (by norm_num) (expPoint57.2.trans (by norm_num)) ((show (3172.291570241469 : ℝ) ≤ (3172.291570559277 : ℝ) from by norm_num).trans expPoint61.1)
  have h68 := ib_add (l:=(6.531564924133)) (u:=(7.224332432322)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(1584.748115826178)) (u:=(3170.291570241469)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.0006308568)) (u:=(0.001262030212)) (i:=(0.0003154284)) (j:=(0.000631015106)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(6.532195780933)) (u:=(7.225594462534)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(3.266097890466)) (u:=(3.612797231267)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(17.544593225786)) (u:=(19.778992476865)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.360763867078)) (u:=(4.490718271851)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.360763867078) (4.490718271851) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.360763867078 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell6 {L : ℝ} (hl : (13.96660849375)≤L) (hu : L≤(14.569947644375)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (13.96660849375) (14.569947644375) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(195.066152817689)) (u:=(212.283374359829)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(10.348580816893)) (u:=(11.261982788681)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-2.22920198959)) (u:=(-2.136891099543)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(8.119378827303)) (u:=(9.125091689138)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(9.812378827303)) (u:=(10.818091689138)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(21.758378827303)) (u:=(22.764091689138)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(8.058733100893)) (u:=(8.406859790805)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(3161.282570238307)) (u:=(4477.677567156877)) h34 expPoint62.1 expPoint66.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(3170.791570238307)) (u:=(4487.186567156877)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(8.061736542299)) (u:=(8.408981184699)) h37 (by norm_num) (expPoint63.2.trans (by norm_num)) ((show (4487.186567156877 : ℝ) ≤ (4487.18656760877 : ℝ) from by norm_num).trans expPoint67.1)
  have h39 := ib_mul (l:=(-7.045692487374)) (u:=(-6.754744163417)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(64.991596077439)) (u:=(70.710964564622)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(32.495798038719)) (u:=(35.355482282311)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(25.450105551345)) (u:=(28.600738118894)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000334285186)) (u:=(0.000473067993)) (i:=(0.000222856791)) (j:=(0.000315378662)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(25.449632483352)) (u:=(28.600403833708)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000222856791)) (u:=(0.000315378662)) (i:=(0.000222856791)) (j:=(0.000315378662)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999684621338)) (u:=(1.999777143209)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.692989478694)) (u:=(0.693035746056)) h47 (by norm_num) (expPoint64.2.trans (by norm_num)) ((show (1.999777143209 : ℝ) ≤ (1.999777143409 : ℝ) from by norm_num).trans expPoint68.1)
  have h49 := ib_mul (l:=(2.771957914776)) (u:=(2.772142984224)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(28.221590398128)) (u:=(31.372546817932)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(33.168312171782)) (u:=(36.319268592743)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(10.557801672282)) (u:=(11.560782252043)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(15.888693164044)) (u:=(16.891673743968)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(3172.291570238307)) (u:=(4488.686567156877)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(8.062209498429)) (u:=(8.409315414025)) h66 (by norm_num) (expPoint65.2.trans (by norm_num)) ((show (4488.686567156877 : ℝ) ≤ (4488.686567608929 : ℝ) from by norm_num).trans expPoint69.1)
  have h68 := ib_add (l:=(7.224332431919)) (u:=(7.571438347716)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(3170.291570238307)) (u:=(4486.686567156877)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.000445763252)) (u:=(0.000630856802)) (i:=(0.000222881626)) (j:=(0.000315428401)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(7.224778195171)) (u:=(7.572069204518)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(3.612389097585)) (u:=(3.786034602259)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(19.501082261629)) (u:=(20.677708346227)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(1.080670481076)) (u:=(3.263009427509)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (1.080670481076) (3.263009427509) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(1.080670481076 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell7 {L : ℝ} (hl : (14.569947644375)≤L) (hu : L≤(15.173286795)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (14.569947644375) (15.173286795) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(212.283374359828)) (u:=(230.228632163322)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(11.261982788467)) (u:=(12.214008283521)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-2.321512879635)) (u:=(-2.229201989589)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(8.940469908832)) (u:=(9.984806293932)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(10.633469908832)) (u:=(11.677806293932)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(22.579469908832)) (u:=(23.623806293932)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(8.406859790804)) (u:=(8.754986480715)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(4477.677567152399)) (u:=(6342.234820808324)) h34 expPoint70.1 expPoint38.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(4487.186567152399)) (u:=(6351.743820808324)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(8.408981184497)) (u:=(8.756484671737)) h37 (by norm_num) (expPoint71.2.trans (by norm_num)) ((show (6351.743820808324 : ℝ) ≤ (6351.743821447327 : ℝ) from by norm_num).trans expPoint39.1)
  have h39 := ib_mul (l:=(-7.336857689695)) (u:=(-7.045692485513)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(70.710964561224)) (u:=(76.676023806366)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(35.355482280612)) (u:=(38.338011903183)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(28.018624590917)) (u:=(31.29231941767)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000236155618)) (u:=(0.000334285188)) (i:=(0.000157437079)) (j:=(0.000222856792)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(28.018290305729)) (u:=(31.292083262052)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000157437079)) (u:=(0.000222856792)) (i:=(0.000157437079)) (j:=(0.000222856792)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999777143208)) (u:=(1.999842562921)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693035745855)) (u:=(0.693068459022)) h47 (by norm_num) (expPoint72.2.trans (by norm_num)) ((show (1.999842562921 : ℝ) ≤ (1.999842563121 : ℝ) from by norm_num).trans expPoint40.1)
  have h49 := ib_mul (l:=(2.77214298342)) (u:=(2.772273836088)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(30.790433289149)) (u:=(34.06435709814)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(35.737155062803)) (u:=(39.011078872951)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(11.375489760545)) (u:=(12.417612075965)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(16.706381252307)) (u:=(17.74850356789)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(4488.686567152399)) (u:=(6353.243820808324)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(8.409315413823)) (u:=(8.756720799477)) h66 (by norm_num) (expPoint73.2.trans (by norm_num)) ((show (6353.243820808324 : ℝ) ≤ (6353.24382144978 : ℝ) from by norm_num).trans expPoint41.1)
  have h68 := ib_add (l:=(7.571438347313)) (u:=(7.918843733168)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(4486.686567152399)) (u:=(6351.243820808324)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.000314898948)) (u:=(0.000445763254)) (i:=(0.000157449474)) (j:=(0.000222881627)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(7.571753246261)) (u:=(7.919289496422)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(3.78587662313)) (u:=(3.959644748211)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(20.492257875437)) (u:=(21.708148316101)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.871321592731)) (u:=(3.131548418495)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.871321592731) (3.131548418495) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.871321592731 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell8 {L : ℝ} (hl : (15.173286795)≤L) (hu : L≤(15.776625945625)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (15.173286795) (15.776625945625) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(230.228632163321)) (u:=(248.901926228168)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(12.21400828329)) (u:=(13.204657301611)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-2.413823769681)) (u:=(-2.321512879635)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(9.800184513609)) (u:=(10.883144421976)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(11.493184513609)) (u:=(12.576144421976)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(23.439184513609)) (u:=(24.522144421976)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(8.754986480715)) (u:=(9.103113170626)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(6342.234820808323)) (u:=(8983.215499336235)) h34 expPoint38.1 expPoint85.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(6351.743820808323)) (u:=(8992.724499336235)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(8.756484671536)) (u:=(9.104171140534)) h37 (by norm_num) (expPoint74.2.trans (by norm_num)) ((show (8992.724499336235 : ℝ) ≤ (8992.724500243065 : ℝ) from by norm_num).trans expPoint86.1)
  have h39 := ib_mul (l:=(-7.628176208236)) (u:=(-7.336857687766)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(76.676023802844)) (u:=(82.885932156133)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(38.338011901422)) (u:=(41.442966078067)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(30.709835693186)) (u:=(34.106108390301)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000166801506)) (u:=(0.00023615562)) (i:=(0.000111201004)) (j:=(0.00015743708)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(30.709599537566)) (u:=(34.105941588795)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000111201004)) (u:=(0.00015743708)) (i:=(0.000111201004)) (j:=(0.00015743708)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.99984256292)) (u:=(1.999888798996)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693068458821)) (u:=(0.693091578613)) h47 (by norm_num) (expPoint75.2.trans (by norm_num)) ((show (1.999888798996 : ℝ) ≤ (1.999888799197 : ℝ) from by norm_num).trans expPoint87.1)
  have h49 := ib_mul (l:=(2.772273835284)) (u:=(2.772366314452)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(33.48187337285)) (u:=(36.878307903247)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(38.428595146504)) (u:=(41.825029678058)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(12.232201747256)) (u:=(13.313320436466)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(17.563093239018)) (u:=(18.644211928391)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(6353.243820808323)) (u:=(8994.224499336235)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(8.756720799276)) (u:=(9.104337928131)) h66 (by norm_num) (expPoint76.2.trans (by norm_num)) ((show (8994.224499336235 : ℝ) ≤ (8994.224500240164 : ℝ) from by norm_num).trans expPoint88.1)
  have h68 := ib_add (l:=(7.918843732766)) (u:=(8.266460861822)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(6351.243820808323)) (u:=(8992.224499336235)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.000222414374)) (u:=(0.00031489895)) (i:=(0.000111207187)) (j:=(0.000157449475)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(7.91906614714)) (u:=(8.266775760772)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(3.95953307357)) (u:=(4.133387880386)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(21.522626312588)) (u:=(22.777599808777)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.661584704832)) (u:=(2.999518109388)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.661584704832) (2.999518109388) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.661584704832 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell9 {L : ℝ} (hl : (15.776625945625)≤L) (hu : L≤(16.37996509625)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (15.776625945625) (16.37996509625) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(248.901926228167)) (u:=(268.303256554369)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(13.204657301361)) (u:=(14.233929842949)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-2.506134659727)) (u:=(-2.41382376968)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(10.698522641634)) (u:=(11.820106073269)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(12.391522641634)) (u:=(13.513106073269)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(24.337522641634)) (u:=(25.459106073269)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(9.103113170625)) (u:=(9.451239860537)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(8983.21549932725)) (u:=(12723.93138815218)) h34 expPoint89.1 expPoint81.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(8992.72449932725)) (u:=(12733.44038815218)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(9.104171140332)) (u:=(9.451986913438)) h37 (by norm_num) (expPoint90.2.trans (by norm_num)) ((show (12733.44038815218 : ℝ) ≤ (12733.440389429079 : ℝ) from by norm_num).trans expPoint82.1)
  have h39 := ib_mul (l:=(-7.919603067723)) (u:=(-7.628176206236)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(82.885932152454)) (u:=(89.340056611804)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(41.442966076227)) (u:=(44.670028305902)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(33.523363008504)) (u:=(37.041852099666)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000117800056)) (u:=(0.000166801508)) (i:=(0.000078533371)) (j:=(0.000111201005)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(33.523196206996)) (u:=(37.04173429961)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000078533371)) (u:=(0.000111201005)) (i:=(0.000078533371)) (j:=(0.000111201005)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999888798995)) (u:=(1.999921466629)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693091578411)) (u:=(0.693107913204)) h47 (by norm_num) (expPoint91.2.trans (by norm_num)) ((show (1.999921466629 : ℝ) ≤ (1.99992146683 : ℝ) from by norm_num).trans expPoint83.1)
  have h49 := ib_mul (l:=(2.772366313644)) (u:=(2.772431652816)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(36.29556252064)) (u:=(39.814165952426)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(41.242284294294)) (u:=(44.760887727237)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(13.127826819643)) (u:=(14.247833077952)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(18.458718311405)) (u:=(19.578724569877)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(8994.22449932725)) (u:=(12734.94038815218)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(9.104337927929)) (u:=(9.452104706557)) h66 (by norm_num) (expPoint92.2.trans (by norm_num)) ((show (12734.94038815218 : ℝ) ≤ (12734.940389431256 : ℝ) from by norm_num).trans expPoint84.1)
  have h68 := ib_add (l:=(8.266460861419)) (u:=(8.614227640248)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(8992.22449932725)) (u:=(12732.94038815218)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.00015707291)) (u:=(0.000222414376)) (i:=(0.000078536455)) (j:=(0.000111207188)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(8.266617934329)) (u:=(8.614450054624)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(4.133308967164)) (u:=(4.307225027312)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(22.592027278569)) (u:=(23.885949597189)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.451573044445)) (u:=(2.8670787947)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.451573044445) (2.8670787947) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.451573044445 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell10 {L : ℝ} (hl : (16.37996509625)≤L) (hu : L≤(16.983304246875)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (16.37996509625) (16.983304246875) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(268.303256554368)) (u:=(288.432623141923)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(14.23392984268)) (u:=(15.301825907536)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-2.598445549772)) (u:=(-2.506134659726)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(11.635484292908)) (u:=(12.79569124781)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(13.328484292908)) (u:=(14.48869124781)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(25.274484292908)) (u:=(26.43469124781)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(9.451239860536)) (u:=(9.799366550447)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(12723.931388139455)) (u:=(18022.325077496466)) h34 expPoint93.1 expPoint97.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(12733.440388139455)) (u:=(18031.834077496466)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(9.451986913236)) (u:=(9.799894034779)) h37 (by norm_num) (expPoint94.2.trans (by norm_num)) ((show (18031.834077496466 : ℝ) ≤ (18031.834079305307 : ℝ) from by norm_num).trans expPoint98.1)
  have h39 := ib_mul (l:=(-8.21110646597)) (u:=(-7.919603065653)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(89.340056607984)) (u:=(96.037923092898)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(44.670028303992)) (u:=(48.018961546449)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(36.458921838022)) (u:=(40.099358480796)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000083186212)) (u:=(0.000117800058)) (i:=(0.000055457475)) (j:=(0.000078533372)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(36.458804037964)) (u:=(40.099275294584)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000055457475)) (u:=(0.000078533372)) (i:=(0.000055457475)) (j:=(0.000078533372)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999921466628)) (u:=(1.999944542525)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693107913002)) (u:=(0.693119451538)) h47 (by norm_num) (expPoint95.2.trans (by norm_num)) ((show (1.999944542525 : ℝ) ≤ (1.999944542725 : ℝ) from by norm_num).trans expPoint99.1)
  have h49 := ib_mul (l:=(2.772431652008)) (u:=(2.772477806152)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(39.231235689972)) (u:=(42.871753100736)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(44.177957463626)) (u:=(47.818474875547)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(14.062280612044)) (u:=(15.221093295128)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(19.393172103806)) (u:=(20.551984787053)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(12734.940388139455)) (u:=(18033.334077496466)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(9.452104706355)) (u:=(9.799977217533)) h66 (by norm_num) (expPoint96.2.trans (by norm_num)) ((show (18033.334077496466 : ℝ) ≤ (18033.334079309895 : ℝ) from by norm_num).trans expPoint100.1)
  have h68 := ib_add (l:=(8.614227639845)) (u:=(8.962100151224)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(12732.940388139455)) (u:=(18031.334077496466)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.000110918026)) (u:=(0.000157072912)) (i:=(0.000055459013)) (j:=(0.000078536456)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(8.614338557871)) (u:=(8.962257224136)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(4.307169278935)) (u:=(4.481128612068)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(23.700341382741)) (u:=(25.033113399121)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.241370893787)) (u:=(2.734349865069)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.241370893787) (2.734349865069) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.241370893787 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell11 {L : ℝ} (hl : (16.983304246875)≤L) (hu : L≤(17.5866433975)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (16.983304246875) (17.5866433975) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(288.432623141922)) (u:=(309.290025990831)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(15.301825907246)) (u:=(16.408345495371)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-2.690756439818)) (u:=(-2.598445549771)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(12.611069467428)) (u:=(13.8098999456)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(14.304069467428)) (u:=(15.5028999456)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(26.250069467428)) (u:=(27.4488999456)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(9.799366550446)) (u:=(10.147493240358)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(18022.325077478443)) (u:=(25527.031802585991)) h34 expPoint101.1 expPoint77.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(18031.834077478443)) (u:=(25536.540802585991)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(9.799894034577)) (u:=(10.147865678172)) h37 (by norm_num) (expPoint102.2.trans (by norm_num)) ((show (25536.540802585991 : ℝ) ≤ (25536.540805154602 : ℝ) from by norm_num).trans expPoint78.1)
  have h39 := ib_mul (l:=(-8.502663925765)) (u:=(-8.21110646383)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(96.037923088937)) (u:=(102.979177822222)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(48.018961544468)) (u:=(51.489588911111)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(39.516297618703)) (u:=(43.278482447281)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000058739356)) (u:=(0.000083186214)) (i:=(0.000039159571)) (j:=(0.000055457476)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(39.516214432489)) (u:=(43.278423707925)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000039159571)) (u:=(0.000055457476)) (i:=(0.000039159571)) (j:=(0.000055457476)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999944542524)) (u:=(1.999960840429)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693119451337)) (u:=(0.693127600683)) h47 (by norm_num) (expPoint103.2.trans (by norm_num)) ((show (1.999960840429 : ℝ) ≤ (1.999960840629 : ℝ) from by norm_num).trans expPoint79.1)
  have h49 := ib_mul (l:=(2.772477805348)) (u:=(2.772510402732)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(42.288692237837)) (u:=(46.050934110657)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(47.235414011491)) (u:=(50.997655885468)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(15.035499257804)) (u:=(16.233058040555)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(20.366390749566)) (u:=(21.56394953248)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(18033.334077478443)) (u:=(25538.040802585991)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(9.799977217331)) (u:=(10.147924415804)) h66 (by norm_num) (expPoint104.2.trans (by norm_num)) ((show (25538.040802585991 : ℝ) ≤ (25538.040805143761 : ℝ) from by norm_num).trans expPoint80.1)
  have h68 := ib_add (l:=(8.962100150821)) (u:=(9.310047349495)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(18031.334077478443)) (u:=(25536.040802585991)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.000078320676)) (u:=(0.000110918028)) (i:=(0.000039160338)) (j:=(0.000055459014)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(8.962178471497)) (u:=(9.310158267523)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(4.481089235748)) (u:=(4.655079133762)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(24.847479985314)) (u:=(26.219028666242)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.031040801186)) (u:=(2.601419960286)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.031040801186) (2.601419960286) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.031040801186 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell12 {L : ℝ} (hl : (17.5866433975)≤L) (hu : L≤(17.888312972812)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (17.5866433975) (17.888312972812) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(309.29002599083)) (u:=(319.991741013275)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(16.408345495061)) (u:=(16.976089110506)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-2.736911884841)) (u:=(-2.690756439817)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(13.67143361022)) (u:=(14.285332670689)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(15.36443361022)) (u:=(15.978332670689)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(27.31043361022)) (u:=(27.924332670689)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(10.147493240357)) (u:=(10.321556585313)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(25527.031802560463)) (u:=(30380.510666671042)) h34 expPoint105.1 expPoint117.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(25536.540802560463)) (u:=(30390.019666671042)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(10.14786567797)) (u:=(10.321869533154)) h37 (by norm_num) (expPoint106.2.trans (by norm_num)) ((show (30390.019666671042 : ℝ) ≤ (30390.019669726035 : ℝ) from by norm_num).trans expPoint118.1)
  have h39 := ib_mul (l:=(-8.648457765339)) (u:=(-8.502663923555)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(102.979177818121)) (u:=(106.540990659453)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(51.48958890906)) (u:=(53.270495329727)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(42.841131143721)) (u:=(44.767831406172)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000049358308)) (u:=(0.000058739358)) (i:=(0.000032905539)) (j:=(0.000039159572)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(42.841072404363)) (u:=(44.767782047864)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000032905539)) (u:=(0.000039159572)) (i:=(0.000032905539)) (j:=(0.000039159572)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999960840428)) (u:=(1.999967094461)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693127600482)) (u:=(0.693130727756)) h47 (by norm_num) (expPoint107.2.trans (by norm_num)) ((show (1.999967094461 : ℝ) ≤ (1.999967094662 : ℝ) from by norm_num).trans expPoint119.1)
  have h49 := ib_mul (l:=(2.772510401928)) (u:=(2.772522911024)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(45.613582806291)) (u:=(47.540304958888)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(50.560304579945)) (u:=(52.487026733699)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(16.09384479622)) (u:=(16.707139505741)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(21.424736287982)) (u:=(22.038030997666)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(25538.040802560463)) (u:=(30391.519666671042)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(10.147924415602)) (u:=(10.321918890246)) h66 (by norm_num) (expPoint108.2.trans (by norm_num)) ((show (30391.519666671042 : ℝ) ≤ (30391.519669740271 : ℝ) from by norm_num).trans expPoint120.1)
  have h68 := ib_add (l:=(9.310047349092)) (u:=(9.484041823937)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(25536.040802560463)) (u:=(30389.519666671042)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.000065812162)) (u:=(0.000078320678)) (i:=(0.000032906081)) (j:=(0.000039160339)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(9.310113161254)) (u:=(9.484120144615)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(4.655056580627)) (u:=(4.742060072308)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(26.079792868609)) (u:=(26.780091069974)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.530342540246)) (u:=(1.84453980208)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.530342540246) (1.84453980208) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.530342540246 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell13 {L : ℝ} (hl : (17.888312972812)≤L) (hu : L≤(18.189982548125)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (17.888312972812) (18.189982548125) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(319.991741013274)) (u:=(330.875465101093)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(16.976089110185)) (u:=(17.553488606456)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-2.783067329864)) (u:=(-2.73691188484)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(14.193021780321)) (u:=(14.816576721616)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(15.886021780321)) (u:=(16.509576721616)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(27.832021780321)) (u:=(28.455576721616)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(10.321556585312)) (u:=(10.495619930269)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(30380.510666640661)) (u:=(36156.786088821139)) h34 expPoint121.1 expPoint113.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(30390.019666640661)) (u:=(36166.295088821139)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(10.321869532952)) (u:=(10.4958828893)) h37 (by norm_num) (expPoint122.2.trans (by norm_num)) ((show (36166.295088821139 : ℝ) ≤ (36166.295092439524 : ℝ) from by norm_num).trans expPoint114.1)
  have h39 := ib_mul (l:=(-8.79425956572)) (u:=(-8.648457763094)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(106.540990655282)) (u:=(110.163557625901)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(53.270495327641)) (u:=(55.081778812951)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(44.476235761921)) (u:=(46.433321049857)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000041475079)) (u:=(0.00004935831)) (i:=(0.000027650053)) (j:=(0.00003290554)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(44.476186403611)) (u:=(46.433279574778)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000027650053)) (u:=(0.00003290554)) (i:=(0.000027650053)) (j:=(0.00003290554)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.99996709446)) (u:=(1.999972349947)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693130727554)) (u:=(0.693133355538)) h47 (by norm_num) (expPoint123.2.trans (by norm_num)) ((show (1.999972349947 : ℝ) ≤ (1.999972350147 : ℝ) from by norm_num).trans expPoint115.1)
  have h49 := ib_mul (l:=(2.772522910216)) (u:=(2.772533422152)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(47.248709313827)) (u:=(49.20581299693)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(52.195431087481)) (u:=(54.152534771741)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(16.614321728728)) (u:=(17.237287179768)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(21.94521322049)) (u:=(22.568178671693)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(30391.519666640661)) (u:=(36167.795088821139)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(10.321918890044)) (u:=(10.495924363521)) h66 (by norm_num) (expPoint124.2.trans (by norm_num)) ((show (36167.795088821139 : ℝ) ≤ (36167.79509246039 : ℝ) from by norm_num).trans expPoint116.1)
  have h68 := ib_add (l:=(9.484041823534)) (u:=(9.658047297212)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(30389.519666640661)) (u:=(36165.795088821139)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.00005530087)) (u:=(0.000065812164)) (i:=(0.000027650435)) (j:=(0.000032906082)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(9.484097124404)) (u:=(9.658113109376)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(4.742048562202)) (u:=(4.829056554688)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(26.687261782692)) (u:=(27.397235226381)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.43478655394)) (u:=(1.768314938924)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.43478655394) (1.768314938924) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.43478655394 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell14 {L : ℝ} (hl : (18.189982548125)≤L) (hu : L≤(18.491652123437)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (18.189982548125) (18.491652123437) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(330.875465101092)) (u:=(341.941198254213)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(17.553488606124)) (u:=(18.140543983215)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-2.829222774886)) (u:=(-2.783067329863)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(14.724265831238)) (u:=(15.357476653352)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(16.417265831238)) (u:=(17.050476653352)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(28.363265831238)) (u:=(28.996476653352)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(10.495619930268)) (u:=(10.669683275224)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(36156.786088784981)) (u:=(43031.310257258159)) h34 expPoint125.1 expPoint129.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(36166.295088784981)) (u:=(43040.819257258159)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(10.495882889098)) (u:=(10.669904229543)) h37 (by norm_num) (expPoint126.2.trans (by norm_num)) ((show (43040.819257258159 : ℝ) ≤ (43040.819261600831 : ℝ) from by norm_num).trans expPoint130.1)
  have h39 := ib_mul (l:=(-8.940068055793)) (u:=(-8.79425956344)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(110.16355762166)) (u:=(113.84685626762)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(55.08177881083)) (u:=(56.92342813381)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(46.141710755037)) (u:=(48.12916857037)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000034850637)) (u:=(0.000041475081)) (i:=(0.000023233758)) (j:=(0.000027650054)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(46.141669279956)) (u:=(48.129133719733)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000023233758)) (u:=(0.000027650054)) (i:=(0.000023233758)) (j:=(0.000027650054)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999972349946)) (u:=(1.999976766242)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693133355337)) (u:=(0.693135563714)) h47 (by norm_num) (expPoint127.2.trans (by norm_num)) ((show (1.999976766242 : ℝ) ≤ (1.999976766443 : ℝ) from by norm_num).trans expPoint131.1)
  have h49 := ib_mul (l:=(2.772533421348)) (u:=(2.772542254856)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(48.914202701304)) (u:=(50.901675974589)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(53.860924474958)) (u:=(55.8483977494)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(17.144464739335)) (u:=(17.777097131171)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(22.475356231097)) (u:=(23.107988623096)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(36167.795088784981)) (u:=(43042.319257258159)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(10.495924363319)) (u:=(10.669939079573)) h66 (by norm_num) (expPoint128.2.trans (by norm_num)) ((show (43042.319257258159 : ℝ) ≤ (43042.319261580693 : ℝ) from by norm_num).trans expPoint132.1)
  have h68 := ib_add (l:=(9.658047296809)) (u:=(9.832062013264)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(36165.795088784981)) (u:=(43040.319257258159)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.000046468056)) (u:=(0.000055300872)) (i:=(0.000023234028)) (j:=(0.000027650436)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(9.658093764865)) (u:=(9.832117314136)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(4.829046882432)) (u:=(4.916058657068)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(27.304403113529)) (u:=(28.024047280164)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.339218551074)) (u:=(1.692073539823)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.339218551074) (1.692073539823) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.339218551074 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell15 {L : ℝ} (hl : (18.491652123437)≤L) (hu : L≤(18.79332169875)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (18.491652123437) (18.79332169875) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(341.941198254212)) (u:=(353.188940472708)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(18.140543982872)) (u:=(18.737255240788)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-2.875378219909)) (u:=(-2.829222774885)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(15.265165762963)) (u:=(15.908032465903)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(16.958165762963)) (u:=(17.601032465903)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(28.904165762963)) (u:=(29.547032465903)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(10.669683275223)) (u:=(10.843746620179)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(43031.310257215127)) (u:=(51212.894251928909)) h34 expPoint133.1 expPoint109.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(43040.819257215127)) (u:=(51222.403251928909)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(10.669904229341)) (u:=(10.843932278939)) h37 (by norm_num) (expPoint134.2.trans (by norm_num)) ((show (51222.403251928909 : ℝ) ≤ (51222.403257059469 : ℝ) from by norm_num).trans expPoint110.1)
  have h39 := ib_mul (l:=(-9.085882167311)) (u:=(-8.940068053478)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(113.846856263308)) (u:=(117.590867270216)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(56.923428131654)) (u:=(58.795433635108)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(47.837545964343)) (u:=(49.85536558163)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.00002928406)) (u:=(0.000034850639)) (i:=(0.000019522707)) (j:=(0.000023233759)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(47.837511113704)) (u:=(49.85533629757)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000019522707)) (u:=(0.000023233759)) (i:=(0.000019522707)) (j:=(0.000023233759)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999976766241)) (u:=(1.999980477293)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693135563512)) (u:=(0.693137419259)) h47 (by norm_num) (expPoint135.2.trans (by norm_num)) ((show (1.999980477293 : ℝ) ≤ (1.999980477493 : ℝ) from by norm_num).trans expPoint111.1)
  have h49 := ib_mul (l:=(2.772542254048)) (u:=(2.772549677036)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(50.610053367752)) (u:=(52.627885974606)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(55.556775141406)) (u:=(57.574607749417)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(17.684270771955)) (u:=(18.326566839806)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(23.015162263717)) (u:=(23.657458331731)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(43042.319257215127)) (u:=(51223.903251928909)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(10.669939079371)) (u:=(10.843961562572)) h66 (by norm_num) (expPoint136.2.trans (by norm_num)) ((show (51223.903251928909 : ℝ) ≤ (51223.903257080444 : ℝ) from by norm_num).trans expPoint112.1)
  have h68 := ib_add (l:=(9.832062012861)) (u:=(10.006084496263)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(43040.319257215127)) (u:=(51221.903251928909)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.000039045796)) (u:=(0.000046468058)) (i:=(0.000019522898)) (j:=(0.000023234029)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(9.832101058657)) (u:=(10.006130964321)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(4.916050529328)) (u:=(5.003065482161)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(27.931212793045)) (u:=(28.660523813892)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.243641949071)) (u:=(1.615819672858)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.243641949071) (1.615819672858) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.243641949071 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell16 {L : ℝ} (hl : (18.79332169875)≤L) (hu : L≤(19.094991274062)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (18.79332169875) (19.094991274062) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(353.188940472707)) (u:=(364.618691756504)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(18.737255240434)) (u:=(19.343622379172)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-2.921533664932)) (u:=(-2.875378219908)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(15.815721575502)) (u:=(16.468244159264)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(17.508721575502)) (u:=(18.161244159264)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(29.454721575502)) (u:=(30.107244159264)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(10.843746620178)) (u:=(11.017809965134)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(51212.894251877695)) (u:=(60950.050602209304)) h34 expPoint137.1 expPoint145.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(51222.403251877695)) (u:=(60959.559602209304)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(10.843932278737)) (u:=(11.017965966062)) h37 (by norm_num) (expPoint138.2.trans (by norm_num)) ((show (60959.559602209304 : ℝ) ≤ (60959.559608352502 : ℝ) from by norm_num).trans expPoint146.1)
  have h39 := ib_mul (l:=(-9.231701002552)) (u:=(-9.085882164961)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(117.590867265834)) (u:=(121.395574029301)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(58.795433632917)) (u:=(60.697787014651)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(49.563732630365)) (u:=(51.61190484969)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000024606475)) (u:=(0.000029284062)) (i:=(0.000016404317)) (j:=(0.000019522708)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(49.563703346303)) (u:=(51.611880243215)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000016404317)) (u:=(0.000019522708)) (i:=(0.000016404317)) (j:=(0.000019522708)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999980477292)) (u:=(1.999983595683)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693137419058)) (u:=(0.693138978468)) h47 (by norm_num) (expPoint139.2.trans (by norm_num)) ((show (1.999983595683 : ℝ) ≤ (1.999983595883 : ℝ) from by norm_num).trans expPoint147.1)
  have h49 := ib_mul (l:=(2.772549676232)) (u:=(2.772555913872)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(52.336253022535)) (u:=(54.384436157087)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(57.282974796189)) (u:=(59.331157931898)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(18.233737187598)) (u:=(18.885694128468)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(23.56462867936)) (u:=(24.216585620393)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(51223.903251877695)) (u:=(60961.059602209304)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(10.84396156237)) (u:=(11.017990572236)) h66 (by norm_num) (expPoint140.2.trans (by norm_num)) ((show (60961.059602209304 : ℝ) ≤ (60961.059608337743 : ℝ) from by norm_num).trans expPoint148.1)
  have h68 := ib_add (l:=(10.00608449586)) (u:=(10.180113505927)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(51221.903251877695)) (u:=(60959.059602209304)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.000032808904)) (u:=(0.000039045798)) (i:=(0.000016404452)) (j:=(0.000019522899)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(10.006117304764)) (u:=(10.180152551725)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(5.003058652382)) (u:=(5.090076275863)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(28.567687331742)) (u:=(29.306661896256)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.148059679246)) (u:=(1.539556827522)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.148059679246) (1.539556827522) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.148059679246 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell17 {L : ℝ} (hl : (19.094991274062)≤L) (hu : L≤(19.396660849375)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (19.094991274062) (19.396660849375) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(364.618691756503)) (u:=(376.230452105677)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(19.343622378807)) (u:=(19.95964539837)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-2.967689109955)) (u:=(-2.921533664931)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(16.375933268852)) (u:=(17.038111733439)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(18.068933268852)) (u:=(18.731111733439)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(30.014933268852)) (u:=(30.677111733439)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(11.017809965133)) (u:=(11.19187331009)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(60950.050602148353)) (u:=(72538.541761397706)) h34 expPoint149.1 expPoint141.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(60959.559602148353)) (u:=(72548.050761397706)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(11.01796596586)) (u:=(11.192004390532)) h37 (by norm_num) (expPoint150.2.trans (by norm_num)) ((show (72548.050761397706 : ℝ) ≤ (72548.050768722651 : ℝ) from by norm_num).trans expPoint142.1)
  have h39 := ib_mul (l:=(-9.377523807106)) (u:=(-9.231701000167)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(121.395574024849)) (u:=(125.260962277688)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(60.697787012424)) (u:=(62.630481138844)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(51.320263205318)) (u:=(53.398780138677)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.00002067595)) (u:=(0.000024606477)) (i:=(0.000013783967)) (j:=(0.000016404318)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(51.320238598841)) (u:=(53.398759462727)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000013783967)) (u:=(0.000016404318)) (i:=(0.000013783967)) (j:=(0.000016404318)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999983595682)) (u:=(1.999986216033)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693138978267)) (u:=(0.693140288653)) h47 (by norm_num) (expPoint151.2.trans (by norm_num)) ((show (1.999986216033 : ℝ) ≤ (1.999986216233 : ℝ) from by norm_num).trans expPoint143.1)
  have h49 := ib_mul (l:=(2.772555913068)) (u:=(2.772561154612)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(54.092794511909)) (u:=(56.171320617339)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(59.039516285563)) (u:=(61.11804239215)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(18.792861709156)) (u:=(19.454477117635)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(24.123753200918)) (u:=(24.78536860956)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(60961.059602148353)) (u:=(72549.550761397706)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(11.017990572034)) (u:=(11.19202506627)) h66 (by norm_num) (expPoint152.2.trans (by norm_num)) ((show (72549.550761397706 : ℝ) ≤ (72549.550768719506 : ℝ) from by norm_num).trans expPoint144.1)
  have h68 := ib_add (l:=(10.180113505524)) (u:=(10.354147999961)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(60959.059602148353)) (u:=(72547.550761397706)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.000027568124)) (u:=(0.000032808906)) (i:=(0.000013784062)) (j:=(0.000016404453)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(10.180141073648)) (u:=(10.354180808867)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(5.090070536824)) (u:=(5.177090404434)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(29.213823737742)) (u:=(29.962459013994)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.052474254858)) (u:=(1.463287995697)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.052474254858) (1.463287995697) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.052474254858 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell18 {L : ℝ} (hl : (19.396660849375)≤L) (hu : L≤(19.547495637031)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (19.396660849375) (19.547495637031) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(376.230452105676)) (u:=(382.104585679746)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(19.959645397993)) (u:=(20.271277863273)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-2.990766832466)) (u:=(-2.967689109954)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(16.968878565527)) (u:=(17.303588753319)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(18.661878565527)) (u:=(18.996588753319)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(30.607878565527)) (u:=(30.942588753319)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(11.191873310089)) (u:=(11.278904982567)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(72538.541761325167)) (u:=(79134.560706976953)) h34 expPoint153.1 expPoint161.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(72548.050761325167)) (u:=(79144.069706976953)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(11.19200439033)) (u:=(11.279025137865)) h37 (by norm_num) (expPoint154.2.trans (by norm_num)) ((show (79144.069706976953 : ℝ) ≤ (79144.069714968202 : ℝ) from by norm_num).trans expPoint162.1)
  have h39 := ib_mul (l:=(-9.450436495607)) (u:=(-9.377523804687)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(125.260962273165)) (u:=(127.216408060591)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(62.630481136582)) (u:=(63.608204030296)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(53.180044640975)) (u:=(54.230680225609)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000018952777)) (u:=(0.000020675952)) (i:=(0.000012635185)) (j:=(0.000013783968)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(53.180023965023)) (u:=(54.230661272832)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000012635185)) (u:=(0.000013783968)) (i:=(0.000012635185)) (j:=(0.000013783968)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999986216032)) (u:=(1.999987364815)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693140288452)) (u:=(0.693140863048)) h47 (by norm_num) (expPoint155.2.trans (by norm_num)) ((show (1.999987364815 : ℝ) ≤ (1.999987365016 : ℝ) from by norm_num).trans expPoint163.1)
  have h49 := ib_mul (l:=(2.772561153808)) (u:=(2.772563452192)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(55.952585118831)) (u:=(57.003224725024)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(60.899306892485)) (u:=(61.949946499835)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(19.38485144557)) (u:=(19.719280419468)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(24.715742937332)) (u:=(25.050171911393)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(72549.550761325167)) (u:=(79145.569706976953)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(11.192025066068)) (u:=(11.279044090463)) h66 (by norm_num) (expPoint156.2.trans (by norm_num)) ((show (79145.569706976953 : ℝ) ≤ (79145.569714919997 : ℝ) from by norm_num).trans expPoint164.1)
  have h68 := ib_add (l:=(10.354147999558)) (u:=(10.441167024154)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(72547.550761325167)) (u:=(79143.569706976953)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.00002527053)) (u:=(0.000027568126)) (i:=(0.000012635265)) (j:=(0.000013784063)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(10.354173270088)) (u:=(10.44119459228)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(5.177086635044)) (u:=(5.22059729614)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(29.892829572376)) (u:=(30.270769207533)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.337109357994)) (u:=(1.049759180943)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.337109357994) (1.049759180943) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.337109357994 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell19 {L : ℝ} (hl : (19.547495637031)≤L) (hu : L≤(19.698330424687)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (19.547495637031) (19.698330424687) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(382.104585679745)) (u:=(388.02422152015)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(20.271277862889)) (u:=(20.585324298378)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-3.013844554978)) (u:=(-2.990766832465)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(17.257433307911)) (u:=(17.594557465913)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(18.950433307911)) (u:=(19.287557465913)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(30.896433307911)) (u:=(31.233557465913)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(11.278904982566)) (u:=(11.365936655045)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(79134.560706897818)) (u:=(86330.363779452665)) h34 expPoint165.1 expPoint157.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(79144.069706897818)) (u:=(86339.872779452665)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(11.279025137663)) (u:=(11.366046795726)) h37 (by norm_num) (expPoint166.2.trans (by norm_num)) ((show (86339.872779452665 : ℝ) ≤ (86339.872788165045 : ℝ) from by norm_num).trans expPoint158.1)
  have h39 := ib_mul (l:=(-9.523349947019)) (u:=(-9.45043649317)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(127.216408056033)) (u:=(129.187019762634)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(63.608204028016)) (u:=(64.593509881317)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(54.084854080997)) (u:=(55.143073388147)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000017373201)) (u:=(0.000018952779)) (i:=(0.000011582134)) (j:=(0.000012635186)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(54.084835128218)) (u:=(55.143056014946)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000011582134)) (u:=(0.000012635186)) (i:=(0.000011582134)) (j:=(0.000012635186)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999987364814)) (u:=(1.999988417866)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693140862846)) (u:=(0.693141389577)) h47 (by norm_num) (expPoint167.2.trans (by norm_num)) ((show (1.999988417866 : ℝ) ≤ (1.999988418067 : ℝ) from by norm_num).trans expPoint159.1)
  have h49 := ib_mul (l:=(2.772563451384)) (u:=(2.772565558308)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(56.857398579602)) (u:=(57.915621573254)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(61.804120353256)) (u:=(62.862343348065)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(19.672862515285)) (u:=(20.009705356383)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(25.003754007047)) (u:=(25.340596848308)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(79145.569706897818)) (u:=(86341.372779452665)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(11.279044090261)) (u:=(11.366064168776)) h66 (by norm_num) (expPoint168.2.trans (by norm_num)) ((show (86341.372779452665 : ℝ) ≤ (86341.372788121737 : ℝ) from by norm_num).trans expPoint160.1)
  have h68 := ib_add (l:=(10.441167023751)) (u:=(10.528187102467)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(79143.569706897818)) (u:=(86339.372779452665)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.000023164402)) (u:=(0.000025270532)) (i:=(0.000011582201)) (j:=(0.000012635266)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(10.441190188153)) (u:=(10.528212372999)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(5.220595094076)) (u:=(5.2641061865)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(30.224349101123)) (u:=(30.604703034808)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.291730273103)) (u:=(1.00920836479)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.291730273103) (1.00920836479) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.291730273103 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell20 {L : ℝ} (hl : (19.698330424687)≤L) (hu : L≤(19.849165212343)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (19.698330424687) (19.849165212343) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(388.024221520149)) (u:=(393.989359626888)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(20.585324297989)) (u:=(20.901784703687)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-3.036922277489)) (u:=(-3.013844554977)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(17.5484020205)) (u:=(17.88794014871)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(19.2414020205)) (u:=(19.58094014871)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(31.1874020205)) (u:=(31.52694014871)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(11.365936655044)) (u:=(11.452968327522)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(86330.363779366333)) (u:=(94180.490088044259)) h34 expPoint169.1 expPoint173.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(86339.872779366333)) (u:=(94189.999088044259)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(11.366046795524)) (u:=(11.453069288235)) h37 (by norm_num) (expPoint170.2.trans (by norm_num)) ((show (94189.999088044259 : ℝ) ≤ (94189.999097484346 : ℝ) from by norm_num).trans expPoint174.1)
  have h39 := ib_mul (l:=(-9.596264097763)) (u:=(-9.523349944564)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(129.187019758041)) (u:=(131.172796121112)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(64.59350987902)) (u:=(65.586398060556)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(54.997245781257)) (u:=(56.063048115992)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000015925257)) (u:=(0.000017373203)) (i:=(0.000010616838)) (j:=(0.000011582135)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(54.997228408054)) (u:=(56.063032190735)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000010616838)) (u:=(0.000011582135)) (i:=(0.000010616838)) (j:=(0.000011582135)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999988417865)) (u:=(1.999989383162)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693141389375)) (u:=(0.693141872227)) h47 (by norm_num) (expPoint171.2.trans (by norm_num)) ((show (1.999989383162 : ℝ) ≤ (1.999989383362 : ℝ) from by norm_num).trans expPoint175.1)
  have h49 := ib_mul (l:=(2.7725655575)) (u:=(2.772567488908)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(57.769793965554)) (u:=(58.835599679643)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(62.716515739208)) (u:=(63.782321454454)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(19.963286986741)) (u:=(20.302543482719)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(25.294178478503)) (u:=(25.633434974644)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(86341.372779366333)) (u:=(94191.499088044259)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(11.366064168574)) (u:=(11.453085213366)) h66 (by norm_num) (expPoint172.2.trans (by norm_num)) ((show (94191.499088044259 : ℝ) ≤ (94191.49909750268 : ℝ) from by norm_num).trans expPoint176.1)
  have h68 := ib_add (l:=(10.528187102064)) (u:=(10.615208147057)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(86339.372779366333)) (u:=(94189.499088044259)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.000021233788)) (u:=(0.000023164404)) (i:=(0.000010616894)) (j:=(0.000011582202)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(10.528208335852)) (u:=(10.615231311461)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(5.264104167926)) (u:=(5.307615655731)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(30.558282646429)) (u:=(30.941050630375)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.246351390125)) (u:=(0.968657502281)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.246351390125) (0.968657502281) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.246351390125 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCell21 {L : ℝ} (hl : (19.849165212343)≤L) (hu : L≤(20)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (19.849165212343) (20) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(393.989359626887)) (u:=(400)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(20.901784703292)) (u:=(21.2206590792)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-3.06)) (u:=(-3.036922277488)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(17.841784703292)) (u:=(18.183736801712)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(19.534784703292)) (u:=(19.876736801712)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(31.480784703292)) (u:=(31.822736801712)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (0.577 : ℝ)
  have h34 := ib_mul (l:=(11.452968327521)) (u:=(11.54)) h33 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := ib_exp (l:=(94180.490087950077)) (u:=(102744.438050708148)) h34 expPoint177.1 expPoint5.2
  have h36 := ib_point (9.509 : ℝ)
  have h37 := ib_add (l:=(94189.999087950077)) (u:=(102753.947050708148)) h35 h36 (by norm_num) (by norm_num)
  have h38 := ib_log (l:=(11.453069288033)) (u:=(11.54009254584)) h37 (by norm_num) (expPoint178.2.trans (by norm_num)) ((show (102753.947050708148 : ℝ) ≤ (102753.947061035765 : ℝ) from by norm_num).trans expPoint7.1)
  have h39 := ib_mul (l:=(-9.669178889563)) (u:=(-9.59626409529)) h22 h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sq_any (l:=(131.172796116484)) (u:=(133.173735966552)) h38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h41 := ib_div (l:=(65.586398058242)) (u:=(66.586867983276)) (i:=(0.5)) (j:=(0.5)) h40 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h42 := ib_add (l:=(55.917219168679)) (u:=(56.990603887986)) h39 h41 (by norm_num) (by norm_num)
  have h43 := ib_div (l:=(0.000014597979)) (u:=(0.000015925259)) (i:=(0.000009731986)) (j:=(0.000010616839)) h24 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h44 := ib_sub (l:=(55.91720324342)) (u:=(56.990589290007)) h42 h43 (by norm_num) (by norm_num)
  have h45 := ib_point (4 : ℝ)
  have h46 := ib_div (l:=(0.000009731986)) (u:=(0.000010616839)) (i:=(0.000009731986)) (j:=(0.000010616839)) h7 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h47 := ib_sub (l:=(1.999989383161)) (u:=(1.999990268014)) h19 h46 (by norm_num) (by norm_num)
  have h48 := ib_log (l:=(0.693141872026)) (u:=(0.693142314656)) h47 (by norm_num) (expPoint179.2.trans (by norm_num)) ((show (1.999990268014 : ℝ) ≤ (1.999990268215 : ℝ) from by norm_num).trans expPoint9.1)
  have h49 := ib_mul (l:=(2.772567488104)) (u:=(2.772569258624)) h45 h48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_add (l:=(58.689770731524)) (u:=(59.763158548631)) h44 h49 (by norm_num) (by norm_num)
  have h51 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h52 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h53 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h52 h54 (by norm_num) (by norm_num)
  have h56 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h57 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h55 h56 (by norm_num) (by norm_num)
  have h58 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h58 (by norm_num) (by norm_num)
  have h60 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h59 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h61 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h45 h60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h62 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h57 h61 (by norm_num) (by norm_num)
  have h63 := ib_sub (l:=(63.636492505178)) (u:=(64.709880323442)) h50 h62 (by norm_num) (by norm_num)
  have h64 := ib_div (l:=(20.256124686408)) (u:=(20.597794640736)) (i:=(0.318309886183)) (j:=(0.318309886184)) h63 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := ib_add (l:=(25.58701617817)) (u:=(25.928686132661)) h32 h64 (by norm_num) (by norm_num)
  have h66 := ib_add (l:=(94191.499087950077)) (u:=(102755.447050708148)) h37 h24 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(11.453085213164)) (u:=(11.540107143713)) h66 (by norm_num) (expPoint180.2.trans (by norm_num)) ((show (102755.447050708148 : ℝ) ≤ (102755.447061053589 : ℝ) from by norm_num).trans expPoint15.1)
  have h68 := ib_add (l:=(10.615208146654)) (u:=(10.702230077404)) h22 h67 (by norm_num) (by norm_num)
  have h69 := ib_sub (l:=(94189.499087950077)) (u:=(102753.447050708148)) h37 h28 (by norm_num) (by norm_num)
  have h70 := ib_div (l:=(0.000019464066)) (u:=(0.00002123379)) (i:=(0.000009732033)) (j:=(0.000010616895)) h19 h69 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(10.61522761072)) (u:=(10.702251311194)) h68 h70 (by norm_num) (by norm_num)
  have h72 := ib_mul (l:=(5.30761380536)) (u:=(5.351125655597)) h28 h71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h73 := ib_add (l:=(30.89462998353)) (u:=(31.279811788258)) h65 h72 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(0.200972915034)) (u:=(0.928106818182)) h17 h73 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowLowBudget 1 (epCutoff L)) (0.200972915034) (0.928106818182) := by
    convert h74 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.200972915034 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell0 {L : ℝ} (hl : (19)≤L) (hu : L≤(19.8125)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (19) (19.8125) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(361)) (u:=(392.53515625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(19.151644818617)) (u:=(20.824636818455)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-3.0313125)) (u:=(-2.907)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(16.120332318617)) (u:=(17.917636818455)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(17.813332318617)) (u:=(19.610636818455)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(29.759332318617)) (u:=(31.556636818455)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(10.963)) (u:=(11.4318125)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(57699.28149544338)) (u:=(92208.952174558345)) h63 expPoint185.1 expPoint195.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(57708.79049544338)) (u:=(92218.461174558345)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(10.963164789066)) (u:=(11.431915619261)) h66 (by norm_num) (expPoint187.2.trans (by norm_num)) ((show (92218.461174558345 : ℝ) ≤ (92218.461183836747 : ℝ) from by norm_num).trans expPoint196.1)
  have h68 := ib_sq_any (l:=(120.190982192216)) (u:=(130.688694725904)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(60.095491096108)) (u:=(65.344347362952)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-9.578539923657)) (u:=(-9.185784350924)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(50.516951172451)) (u:=(56.158563012028)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(49.679074105941)) (u:=(55.320685945719)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(48.679074105941)) (u:=(54.320685945719)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(3.564689401809)) (u:=(9.206301246586)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(1.134675877767)) (u:=(2.930456701977)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(26.947721727115)) (u:=(28.743502553705)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(27.538060452032)) (u:=(29.333841278637)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.42549103998)) (u:=(4.018576366423)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.42549103998) (4.018576366423) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.42549103998 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell1 {L : ℝ} (hl : (19.8125)≤L) (hu : L≤(20.625)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (19.8125) (20.625) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(392.53515625)) (u:=(425.390625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(20.824636818061)) (u:=(22.567673571533)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-3.155625)) (u:=(-3.0313125)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(17.669011818061)) (u:=(19.536361071533)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(19.362011818061)) (u:=(21.229361071533)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(31.308011818061)) (u:=(33.175361071533)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(11.4318125)) (u:=(11.900625)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(92208.952174558344)) (u:=(147358.695650333976)) h63 expPoint195.1 expPoint193.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(92218.461174558344)) (u:=(147368.204650333976)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(11.43191561906)) (u:=(11.900689527634)) h66 (by norm_num) (expPoint197.2.trans (by norm_num)) ((show (147368.204650333976 : ℝ) ≤ (147368.20466510743 : ℝ) from by norm_num).trans expPoint194.1)
  have h68 := ib_sq_any (l:=(130.688694721307)) (u:=(141.626411233138)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(65.344347360653)) (u:=(70.813205616569)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-9.971314830861)) (u:=(-9.57853992119)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(55.373032529792)) (u:=(61.234665695379)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(54.535155463282)) (u:=(60.39678862907)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(53.535155463282)) (u:=(59.39678862907)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(8.42077075915)) (u:=(14.282403929937)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(2.680414581918)) (u:=(4.546230369373)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(28.493460431266)) (u:=(30.359276221101)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(29.083799156183)) (u:=(30.949614946033)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.358396872028)) (u:=(4.09156191535)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.358396872028) (4.09156191535) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.358396872028 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell2 {L : ℝ} (hl : (20.625)≤L) (hu : L≤(21.4375)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (20.625) (21.4375) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(425.390625)) (u:=(459.56640625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(22.567673571106)) (u:=(24.380755078211)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-3.2799375)) (u:=(-3.155625)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(19.287736071106)) (u:=(21.225130078211)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(20.980736071106)) (u:=(22.918130078211)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(32.926736071106)) (u:=(34.864130078211)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(11.900625)) (u:=(12.3694375)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(147358.695650333975)) (u:=(235493.243027644936)) h63 expPoint193.1 expPoint199.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(147368.204650333975)) (u:=(235502.752027644936)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(11.900689527433)) (u:=(12.369477878363)) h66 (by norm_num) (expPoint198.2.trans (by norm_num)) ((show (235502.752027644936 : ℝ) ≤ (235502.752051274064 : ℝ) from by norm_num).trans expPoint200.1)
  have h68 := ib_sq_any (l:=(141.626411228353)) (u:=(153.003982983312)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(70.813205614176)) (u:=(76.501991491656)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-10.364101838984)) (u:=(-9.971314828299)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(60.449103775192)) (u:=(66.530676663357)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(59.611226708682)) (u:=(65.692799597048)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(58.611226708682)) (u:=(64.692799597048)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(13.49684200455)) (u:=(19.578414897915)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(4.296178242298)) (u:=(6.232003017819)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(30.109224091646)) (u:=(32.045048869547)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(30.699562816563)) (u:=(32.635387594479)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.291348476627)) (u:=(4.164567261648)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.291348476627) (4.164567261648) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.291348476627 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell3 {L : ℝ} (hl : (21.4375)≤L) (hu : L≤(22.25)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (21.4375) (22.25) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(459.56640625)) (u:=(495.0625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(24.380755077751)) (u:=(26.263881338492)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-3.40425)) (u:=(-3.2799375)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(20.976505077751)) (u:=(22.983943838492)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(22.669505077751)) (u:=(24.676943838492)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(34.615505077751)) (u:=(36.622943838492)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(12.3694375)) (u:=(12.83825)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(235493.243027644935)) (u:=(376340.651407983277)) h63 expPoint199.1 expPoint191.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(235502.752027644935)) (u:=(376350.160407983277)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(12.369477878162)) (u:=(12.838275266783)) h66 (by norm_num) (expPoint201.2.trans (by norm_num)) ((show (376350.160407983277 : ℝ) ≤ (376350.16044568737 : ℝ) from by norm_num).trans expPoint192.1)
  have h68 := ib_sq_any (l:=(153.003982978339)) (u:=(164.821311825693)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(76.501991489169)) (u:=(82.410655912847)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-10.756896419581)) (u:=(-10.364101836328)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(65.745095069588)) (u:=(72.046554076519)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(64.907218003078)) (u:=(71.20867701021)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(63.907218003078)) (u:=(70.20867701021)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(18.792833298946)) (u:=(25.094292311077)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(5.981944628443)) (u:=(7.987761329407)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(31.794990477791)) (u:=(33.800807181135)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(32.385329202708)) (u:=(34.391145906067)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.224359171684)) (u:=(4.237614635784)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.224359171684) (4.237614635784) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.224359171684 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell4 {L : ℝ} (hl : (22.25)≤L) (hu : L≤(23.0625)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (22.25) (23.0625) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(495.0625)) (u:=(531.87890625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(26.263881337996)) (u:=(28.217052352373)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-3.5285625)) (u:=(-3.40425)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(22.735318837996)) (u:=(24.812802352373)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(24.428318837996)) (u:=(26.505802352373)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(36.374318837996)) (u:=(38.451802352373)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(12.83825)) (u:=(13.3070625)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(376340.651407983276)) (u:=(601428.236671566582)) h63 expPoint191.1 expPoint205.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(376350.160407983276)) (u:=(601437.745671566582)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(12.838275266582)) (u:=(13.307078310673)) h66 (by norm_num) (expPoint202.2.trans (by norm_num)) ((show (601437.745671566582 : ℝ) ≤ (601437.745731921685 : ℝ) from by norm_num).trans expPoint206.1)
  have h68 := ib_sq_any (l:=(164.821311820531)) (u:=(177.078333166384)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(82.410655910265)) (u:=(88.539166583192)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-11.149695738766)) (u:=(-10.756896416831)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(71.260960171499)) (u:=(77.782270166361)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(70.423083104989)) (u:=(76.944393100052)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(69.423083104989)) (u:=(75.944393100052)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(24.308698400857)) (u:=(30.830008400919)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(7.737699021233)) (u:=(9.813496465149)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(33.550744870581)) (u:=(35.626542316877)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(34.141083595498)) (u:=(36.216881041809)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.157437796187)) (u:=(4.310718756875)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.157437796187) (4.310718756875) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.157437796187 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell5 {L : ℝ} (hl : (23.0625)≤L) (hu : L≤(23.875)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (23.0625) (23.875) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(531.87890625)) (u:=(570.015625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(28.21705235184)) (u:=(30.240268119856)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-3.652875)) (u:=(-3.5285625)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(24.56417735184)) (u:=(26.711705619856)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(26.25717735184)) (u:=(28.404705619856)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(38.20317735184)) (u:=(40.350705619856)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(13.3070625)) (u:=(13.775875)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(601428.23667156658)) (u:=(961139.655024248231)) h63 expPoint205.1 expPoint203.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(601437.74567156658)) (u:=(961149.164024248231)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(13.307078310472)) (u:=(13.775884893515)) h66 (by norm_num) (expPoint207.2.trans (by norm_num)) ((show (961149.164024248231 : ℝ) ≤ (961149.164120881422 : ℝ) from by norm_num).trans expPoint204.1)
  have h68 := ib_sq_any (l:=(177.078333161034)) (u:=(189.775004599375)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(88.539166580517)) (u:=(94.887502299688)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-11.542498023158)) (u:=(-11.149695735922)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(76.996668557359)) (u:=(83.737806563766)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(76.158791490849)) (u:=(82.899929497457)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(75.158791490849)) (u:=(81.899929497457)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(30.044406786717)) (u:=(36.785544798324)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(9.563431704715)) (u:=(11.709202577971)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(35.376477554063)) (u:=(37.522248429699)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(35.96681627898)) (u:=(38.112587154631)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.090590197209)) (u:=(4.383889340876)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.090590197209) (4.383889340876) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.090590197209 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell6 {L : ℝ} (hl : (23.875)≤L) (hu : L≤(24.6875)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (23.875) (24.6875) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(570.015625)) (u:=(609.47265625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(30.240268119285)) (u:=(32.33352864094)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-3.7771875)) (u:=(-3.652875)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(26.463080619285)) (u:=(28.68065364094)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(28.156080619285)) (u:=(30.37365364094)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(40.102080619285)) (u:=(42.31965364094)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(13.775875)) (u:=(14.2446875)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(961139.655024248227)) (u:=(1535992.792045449406)) h63 expPoint203.1 expPoint209.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(961149.164024248227)) (u:=(1536002.301045449406)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(13.775884893314)) (u:=(14.244693690866)) h66 (by norm_num) (expPoint208.2.trans (by norm_num)) ((show (1536002.301045449406 : ℝ) ≤ (1536002.301200436838 : ℝ) from by norm_num).trans expPoint210.1)
  have h68 := ib_sq_any (l:=(189.775004593836)) (u:=(202.911298346598)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(94.887502296918)) (u:=(101.455649173299)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-11.935302163037)) (u:=(-11.54249802022)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(82.952200133881)) (u:=(89.913151153079)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(82.114323067371)) (u:=(89.07527408677)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(81.114323067371)) (u:=(88.07527408677)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(35.999938363239)) (u:=(42.960889387637)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(11.459136282997)) (u:=(13.674875811343)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(37.272182132345)) (u:=(39.487921663071)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(37.862520857262)) (u:=(40.078260388003)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.023820231282)) (u:=(4.457132783678)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.023820231282) (4.457132783678) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.023820231282 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell7 {L : ℝ} (hl : (24.6875)≤L) (hu : L≤(25.09375)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (24.6875) (25.09375) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(609.47265625)) (u:=(629.6962890625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(32.333528640329)) (u:=(33.406425684082)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-3.83934375)) (u:=(-3.7771875)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(28.494184890329)) (u:=(29.629238184082)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(30.187184890329)) (u:=(31.322238184082)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(42.133184890329)) (u:=(43.268238184082)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(14.2446875)) (u:=(14.47909375)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(1535992.792045449397)) (u:=(1941737.502389851904)) h63 expPoint209.1 expPoint212.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(1536002.301045449397)) (u:=(1941747.011389851904)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(14.244693690665)) (u:=(14.479098647249)) h66 (by norm_num) (expPoint211.2.trans (by norm_num)) ((show (1941747.011389851904 : ℝ) ≤ (1941747.011585178161 : ℝ) from by norm_num).trans expPoint213.1)
  have h68 := ib_sq_any (l:=(202.911298340871)) (u:=(209.644297636768)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(101.455649170435)) (u:=(104.822148818384)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-12.131704700266)) (u:=(-11.935302160004)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(89.323944470169)) (u:=(92.88684665838)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(88.486067403659)) (u:=(92.048969592071)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(87.486067403659)) (u:=(91.048969592071)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(42.371682699527)) (u:=(45.934584892938)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(13.487325497468)) (u:=(14.621432489181)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(39.300371346816)) (u:=(40.434478340909)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(39.890710071733)) (u:=(41.024817065841)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(1.108367824488)) (u:=(3.377528112349)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (1.108367824488) (3.377528112349) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(1.108367824488 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell8 {L : ℝ} (hl : (25.09375)≤L) (hu : L≤(25.5)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (25.09375) (25.5) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(629.6962890625)) (u:=(650.25)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(33.406425683452)) (u:=(34.496833915625)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-3.9015)) (u:=(-3.83934375)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(29.504925683452)) (u:=(30.657490165625)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(31.197925683452)) (u:=(32.350490165625)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(43.143925683452)) (u:=(44.296490165625)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(14.47909375)) (u:=(14.7135)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(1941737.50238985189)) (u:=(2454662.904482963978)) h63 expPoint212.1 expPoint189.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(1941747.01138985189)) (u:=(2454672.413482963978)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(14.479098647048)) (u:=(14.713503873945)) h66 (by norm_num) (expPoint214.2.trans (by norm_num)) ((show (2454672.413482963978 : ℝ) ≤ (2454672.413730468602 : ℝ) from by norm_num).trans expPoint190.1)
  have h68 := ib_sq_any (l:=(209.644297630947)) (u:=(216.487196248595)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(104.822148815473)) (u:=(108.243598124298)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-12.328107463985)) (u:=(-12.131704697187)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(92.494041351488)) (u:=(96.111893427111)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(91.656164284978)) (u:=(95.274016360802)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(90.656164284978)) (u:=(94.274016360802)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(45.541779580846)) (u:=(49.159631661669)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(14.49639867495)) (u:=(15.647996759074)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(40.309444524298)) (u:=(41.461042610802)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(40.899783249215)) (u:=(42.051381335734)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(1.092544347718)) (u:=(3.39670691641)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (1.092544347718) (3.39670691641) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(1.092544347718 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell9 {L : ℝ} (hl : (25.5)≤L) (hu : L≤(25.90625)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (25.5) (25.90625) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(650.25)) (u:=(671.1337890625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(34.496833914974)) (u:=(35.604753335568)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-3.96365625)) (u:=(-3.9015)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(30.533177664974)) (u:=(31.703253335568)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(32.226177664974)) (u:=(33.396253335568)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(44.172177664974)) (u:=(45.342253335568)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(14.7135)) (u:=(14.94790625)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(2454662.904482963956)) (u:=(3103081.630358807612)) h63 expPoint189.1 expPoint222.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(2454672.413482963956)) (u:=(3103091.139358807612)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(14.713503873744)) (u:=(14.947909314469)) h66 (by norm_num) (expPoint215.2.trans (by norm_num)) ((show (3103091.139358807612 : ℝ) ≤ (3103091.139670838771 : ℝ) from by norm_num).trans expPoint223.1)
  have h68 := ib_sq_any (l:=(216.487196242679)) (u:=(223.43999287359)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(108.243598121339)) (u:=(111.719996436795)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-12.524510406865)) (u:=(-12.328107460858)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(95.719087714474)) (u:=(99.391888975937)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(94.881210647964)) (u:=(98.554011909628)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(93.881210647964)) (u:=(97.554011909628)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(48.766825943832)) (u:=(52.439627210495)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(15.522962815687)) (u:=(16.692051768905)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(41.336008665035)) (u:=(42.505097620633)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(41.926347389952)) (u:=(43.095436345565)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(1.076741319409)) (u:=(3.415905945616)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (1.076741319409) (3.415905945616) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(1.076741319409 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell10 {L : ℝ} (hl : (25.90625)≤L) (hu : L≤(26.3125)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (25.90625) (26.3125) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(671.1337890625)) (u:=(692.34765625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(35.604753334896)) (u:=(36.730183943912)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.0258125)) (u:=(-3.96365625)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(31.578940834896)) (u:=(32.766527693912)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(33.271940834896)) (u:=(34.459527693912)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(45.217940834896)) (u:=(46.405527693912)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(14.94790625)) (u:=(15.1823125)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(3103081.630358807578)) (u:=(3922785.318947286098)) h63 expPoint222.1 expPoint220.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(3103091.139358807578)) (u:=(3922794.827947286098)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(14.947909314268)) (u:=(15.18231492414)) h66 (by norm_num) (expPoint224.2.trans (by norm_num)) ((show (3922794.827947286098 : ℝ) ≤ (3922794.828339615162 : ℝ) from by norm_num).trans expPoint221.1)
  have h68 := ib_sq_any (l:=(223.43999286758)) (u:=(230.502686455765)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(111.71999643379)) (u:=(115.251343227883)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-12.72091349147)) (u:=(-12.524510403691)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(98.99908294232)) (u:=(102.726832824192)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(98.16120587581)) (u:=(101.888955757883)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(97.16120587581)) (u:=(100.888955757883)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(52.046821171678)) (u:=(55.77457105875)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(16.567017723343)) (u:=(17.753597365673)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(42.380063572691)) (u:=(43.566643217401)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(42.970402297608)) (u:=(44.156981942333)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(1.060958892563)) (u:=(3.435125396304)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (1.060958892563) (3.435125396304) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(1.060958892563 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell11 {L : ℝ} (hl : (26.3125)≤L) (hu : L≤(26.71875)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (26.3125) (26.71875) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(692.34765625)) (u:=(713.8916015625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(36.730183943218)) (u:=(37.873125740655)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.08796875)) (u:=(-4.0258125)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(32.642215193218)) (u:=(33.847313240655)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(34.335215193218)) (u:=(35.540313240655)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(46.281215193218)) (u:=(47.486313240655)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(15.1823125)) (u:=(15.41671875)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(3922785.318947286044)) (u:=(4959020.255219333984)) h63 expPoint220.1 expPoint226.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(3922794.827947286044)) (u:=(4959029.764219333984)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(15.182314923939)) (u:=(15.416720667615)) h66 (by norm_num) (expPoint225.2.trans (by norm_num)) ((show (4959029.764219333984 : ℝ) ≤ (4959029.764720078389 : ℝ) from by norm_num).trans expPoint227.1)
  have h68 := ib_sq_any (l:=(230.50268644966)) (u:=(237.675276143268)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(115.25134322483)) (u:=(118.837638071634)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-12.917316688186)) (u:=(-12.720913488249)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(102.334026536644)) (u:=(106.116724583385)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(101.496149470134)) (u:=(105.278847517076)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(100.496149470134)) (u:=(104.278847517076)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(55.381764766002)) (u:=(59.164462817943)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(17.628563239279)) (u:=(18.832633425717)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(43.441609088627)) (u:=(44.645679277445)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(44.031947813544)) (u:=(45.236018002377)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(1.045197190841)) (u:=(3.454365427111)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (1.045197190841) (3.454365427111) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(1.045197190841 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell12 {L : ℝ} (hl : (26.71875)≤L) (hu : L≤(27.125)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (26.71875) (27.125) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(713.8916015625)) (u:=(735.765625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(37.87312573994)) (u:=(39.033578725799)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.150125)) (u:=(-4.08796875)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(33.72300073994)) (u:=(34.945609975799)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(35.41600073994)) (u:=(36.638609975799)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(47.36200073994)) (u:=(48.584609975799)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(15.41671875)) (u:=(15.651125)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(4959020.255219333898)) (u:=(6268984.890122683519)) h63 expPoint226.1 expPoint218.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(4959029.764219333898)) (u:=(6268994.399122683519)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(15.416720667414)) (u:=(15.651126516932)) h66 (by norm_num) (expPoint228.2.trans (by norm_num)) ((show (6268994.399122683519 : ℝ) ≤ (6268994.399753683456 : ℝ) from by norm_num).trans expPoint219.1)
  have h68 := ib_sq_any (l:=(237.675276137069)) (u:=(244.957761249012)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(118.837638068534)) (u:=(122.478880624506)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-13.113719973584)) (u:=(-12.917316684918)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(105.72391809495)) (u:=(109.561563939588)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(104.88604102844)) (u:=(108.723686873279)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(103.88604102844)) (u:=(107.723686873279)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(58.771656324308)) (u:=(62.609302174146)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(18.707599235376)) (u:=(19.929159849113)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(44.520645084724)) (u:=(45.742205700841)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(45.110983809641)) (u:=(46.332544425773)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(1.029456314167)) (u:=(3.473626166158)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (1.029456314167) (3.473626166158) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(1.029456314167 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell13 {L : ℝ} (hl : (27.125)≤L) (hu : L≤(27.53125)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (27.125) (27.53125) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(735.765625)) (u:=(757.9697265625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(39.033578725063)) (u:=(40.211542899344)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.21228125)) (u:=(-4.150125)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(34.821297475063)) (u:=(36.061417899344)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(36.514297475063)) (u:=(37.754417899344)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(48.460297475063)) (u:=(49.700417899344)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(15.651125)) (u:=(15.88553125)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(6268984.890122683383)) (u:=(7924987.100269122688)) h63 expPoint218.1 expPoint232.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(6268994.399122683383)) (u:=(7924996.609269122688)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(15.651126516731)) (u:=(15.885532449976)) h66 (by norm_num) (expPoint229.2.trans (by norm_num)) ((show (7924996.609269122688 : ℝ) ≤ (7924996.610069148871 : ℝ) from by norm_num).trans expPoint233.1)
  have h68 := ib_sq_any (l:=(244.95776124272)) (u:=(252.350141219241)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(122.47888062136)) (u:=(126.175070609621)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-13.310123329136)) (u:=(-13.113719970269)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(109.168757292224)) (u:=(113.061350639352)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(108.330880225714)) (u:=(112.223473573043)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(107.330880225714)) (u:=(111.223473573043)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(62.216495521582)) (u:=(66.10908887391)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(19.804125608179)) (u:=(21.043176555183)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(45.617171457527)) (u:=(46.856222406911)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(46.207510182444)) (u:=(47.446561131843)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(1.01373634322)) (u:=(3.4929077169)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (1.01373634322) (3.4929077169) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(1.01373634322 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell14 {L : ℝ} (hl : (27.53125)≤L) (hu : L≤(27.9375)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (27.53125) (27.9375) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(757.9697265625)) (u:=(780.50390625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(40.211542898585)) (u:=(41.407018261288)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.2744375)) (u:=(-4.21228125)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(35.937105398585)) (u:=(37.194737011288)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(37.630105398585)) (u:=(38.887737011288)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(49.576105398585)) (u:=(50.833737011288)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(15.88553125)) (u:=(16.1199375)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(7924987.100269122473)) (u:=(10018435.462874899473)) h63 expPoint232.1 expPoint230.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(7924996.609269122473)) (u:=(10018444.971874899473)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(15.885532449775)) (u:=(16.11993844925)) h66 (by norm_num) (expPoint234.2.trans (by norm_num)) ((show (10018444.971874899473 : ℝ) ≤ (10018444.972879275951 : ℝ) from by norm_num).trans expPoint231.1)
  have h68 := ib_sq_any (l:=(252.350141212854)) (u:=(259.852415607609)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(126.175070606427)) (u:=(129.926207803805)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-13.50652674018)) (u:=(-13.310123325773)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(112.668543866247)) (u:=(116.616084478032)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(111.830666799737)) (u:=(115.778207411723)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(110.830666799737)) (u:=(114.778207411723)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(65.716282095605)) (u:=(69.66382271259)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(20.918142274221)) (u:=(22.174683478787)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(46.731188123569)) (u:=(47.987729330515)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(47.321526848486)) (u:=(48.578068055447)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.998037343138)) (u:=(3.512210162802)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.998037343138) (3.512210162802) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.998037343138 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell15 {L : ℝ} (hl : (27.9375)≤L) (hu : L≤(28.34375)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (27.9375) (28.34375) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(780.50390625)) (u:=(803.3681640625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(41.407018260507)) (u:=(42.620004811633)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.33659375)) (u:=(-4.2744375)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(37.070424510507)) (u:=(38.345567311633)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(38.763424510507)) (u:=(40.038567311633)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(50.709424510507)) (u:=(51.984567311633)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(16.1199375)) (u:=(16.35434375)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(10018435.462874899131)) (u:=(12664884.85771554043)) h63 expPoint230.1 expPoint236.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(10018444.971874899131)) (u:=(12664894.36671554043)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(16.119938449049)) (u:=(16.354344500916)) h66 (by norm_num) (expPoint235.2.trans (by norm_num)) ((show (12664894.36671554043 : ℝ) ≤ (12664894.367983788414 : ℝ) from by norm_num).trans expPoint237.1)
  have h68 := ib_sq_any (l:=(259.852415601128)) (u:=(267.464584054642)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(129.926207800564)) (u:=(133.732292027321)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-13.702930195122)) (u:=(-13.50652673677)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(116.223277605442)) (u:=(120.225765290551)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(115.385400538932)) (u:=(119.387888224242)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(114.385400538932)) (u:=(118.387888224242)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(69.2710158348)) (u:=(73.273503525109)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(22.049649166155)) (u:=(23.323680567381)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(47.862695015503)) (u:=(49.136726419109)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(48.45303374042)) (u:=(49.727065144041)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.982359366466)) (u:=(3.531533571213)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.982359366466) (3.531533571213) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.982359366466 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell16 {L : ℝ} (hl : (28.34375)≤L) (hu : L≤(28.75)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (28.34375) (28.75) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(803.3681640625)) (u:=(826.5625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(42.620004810829)) (u:=(43.850502550379)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.39875)) (u:=(-4.33659375)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(38.221254810829)) (u:=(39.513908800379)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(39.914254810829)) (u:=(41.206908800379)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(51.860254810829)) (u:=(53.152908800379)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(16.35434375)) (u:=(16.58875)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(12664884.857715539892)) (u:=(16010414.904960025706)) h63 expPoint236.1 expPoint216.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(12664894.366715539892)) (u:=(16010424.413960025706)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(16.354344500715)) (u:=(16.588750594026)) h66 (by norm_num) (expPoint238.2.trans (by norm_num)) ((show (16010424.413960025706 : ℝ) ≤ (16010424.415565573966 : ℝ) from by norm_num).trans expPoint217.1)
  have h68 := ib_sq_any (l:=(267.464584048066)) (u:=(275.186646270798)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(133.732292024033)) (u:=(137.593323135399)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-13.899333684789)) (u:=(-13.702930191665)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(119.832958339244)) (u:=(123.890392943734)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(118.995081272734)) (u:=(123.052515877425)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(117.995081272734)) (u:=(122.052515877425)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(72.880696568602)) (u:=(76.938131178292)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(23.198646229689)) (u:=(24.490167778572)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(49.011692079037)) (u:=(50.3032136303)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(49.602030803954)) (u:=(50.893552355232)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.966702455597)) (u:=(3.550877996425)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.966702455597) (3.550877996425) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.966702455597 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell17 {L : ℝ} (hl : (28.75)≤L) (hu : L≤(29.15625)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (28.75) (29.15625) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(826.5625)) (u:=(850.0869140625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(43.850502549551)) (u:=(45.098511477524)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.46090625)) (u:=(-4.39875)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(39.389596299551)) (u:=(40.699761477524)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(41.082596299551)) (u:=(42.392761477524)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(53.028596299551)) (u:=(54.338761477524)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(16.58875)) (u:=(16.82315625)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(16010414.90496002486)) (u:=(20239693.318080659602)) h63 expPoint216.1 expPoint244.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(16010424.41396002486)) (u:=(20239702.827080659602)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(16.588750593825)) (u:=(16.82315671992)) h66 (by norm_num) (expPoint239.2.trans (by norm_num)) ((show (20239702.827080659602 : ℝ) ≤ (20239702.829119577018 : ℝ) from by norm_num).trans expPoint245.1)
  have h68 := ib_sq_any (l:=(275.186646264129)) (u:=(283.01860202299)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(137.593323132064)) (u:=(141.509301011495)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-14.095737201925)) (u:=(-13.899333681285)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(123.497585930139)) (u:=(127.60996733021)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(122.659708863629)) (u:=(126.772090263901)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(121.659708863629)) (u:=(125.772090263901)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(76.545324159497)) (u:=(80.657705564768)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(24.36513342105)) (u:=(25.674145078184)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(50.178179270398)) (u:=(51.487190929912)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(50.768517995315)) (u:=(52.077529654844)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.951066644707)) (u:=(3.570243482209)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.951066644707) (3.570243482209) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.951066644707 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell18 {L : ℝ} (hl : (29.15625)≤L) (hu : L≤(29.5625)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (29.15625) (29.5625) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(850.0869140625)) (u:=(873.94140625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(45.098511476673)) (u:=(46.36403159307)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.5230625)) (u:=(-4.46090625)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(40.575448976673)) (u:=(41.90312534307)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(42.268448976673)) (u:=(43.59612534307)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(54.214448976673)) (u:=(55.54212534307)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(16.82315625)) (u:=(17.0575625)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(20239693.318080658272)) (u:=(25586169.255554448071)) h63 expPoint244.1 expPoint242.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(20239702.827080658272)) (u:=(25586178.764554448071)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(16.823156719719)) (u:=(17.057562871747)) h66 (by norm_num) (expPoint246.2.trans (by norm_num)) ((show (25586178.764554448071 : ℝ) ≤ (25586178.767137876187 : ℝ) from by norm_num).trans expPoint243.1)
  have h68 := ib_sq_any (l:=(283.018602016226)) (u:=(290.960451123602)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(141.509301008113)) (u:=(145.480225561801)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-14.29214074079)) (u:=(-14.095737198374)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(127.217160267323)) (u:=(131.384488363427)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(126.379283200813)) (u:=(130.546611297118)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(125.379283200813)) (u:=(129.546611297118)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(80.264898496681)) (u:=(84.432226597985)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(25.549110704968)) (u:=(26.875612438667)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(51.362156554316)) (u:=(52.688658290395)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(51.952495279233)) (u:=(53.278997015327)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.935451961346)) (u:=(3.589630063837)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.935451961346) (3.589630063837) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.935451961346 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell19 {L : ℝ} (hl : (29.5625)≤L) (hu : L≤(29.96875)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (29.5625) (29.96875) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(873.94140625)) (u:=(898.1259765625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(46.364031592195)) (u:=(47.647062897016)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.58521875)) (u:=(-4.5230625)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(41.778812842195)) (u:=(43.124000397016)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(43.471812842195)) (u:=(44.817000397016)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(55.417812842195)) (u:=(56.763000397016)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(17.0575625)) (u:=(17.29196875)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(25586169.25555444599)) (u:=(32344959.327474663853)) h63 expPoint242.1 expPoint248.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(25586178.76455444599)) (u:=(32344968.836474663853)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(17.057562871546)) (u:=(17.291969044088)) h66 (by norm_num) (expPoint247.2.trans (by norm_num)) ((show (32344968.836474663853 : ℝ) ≤ (32344968.839740458029 : ℝ) from by norm_num).trans expPoint249.1)
  have h68 := ib_sq_any (l:=(290.960451116744)) (u:=(299.012193421698)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(145.480225558372)) (u:=(149.506096710849)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-14.488544296843)) (u:=(-14.292140737192)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(130.991681261529)) (u:=(135.213955973657)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(130.153804195019)) (u:=(134.376078907348)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(129.153804195019)) (u:=(133.376078907348)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(84.039419490887)) (u:=(88.261694208215)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(26.750578053029)) (u:=(28.094569837824)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(52.563623902377)) (u:=(53.907615689552)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(53.153962627294)) (u:=(54.497954414484)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.919858427711)) (u:=(3.609037769722)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.919858427711) (3.609037769722) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.919858427711 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell20 {L : ℝ} (hl : (29.96875)≤L) (hu : L≤(30.375)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (29.96875) (30.375) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(898.1259765625)) (u:=(922.640625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(47.647062896117)) (u:=(48.947605389363)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.647375)) (u:=(-4.58521875)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(42.999687896117)) (u:=(44.362386639363)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(44.692687896117)) (u:=(46.055386639363)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(56.638687896117)) (u:=(58.001386639363)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(17.29196875)) (u:=(17.526375)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(32344959.327474660608)) (u:=(40889137.54327931165)) h63 expPoint248.1 expPoint240.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(32344968.836474660608)) (u:=(40889147.05227931165)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(17.291969043887)) (u:=(17.526375232656)) h66 (by norm_num) (expPoint250.2.trans (by norm_num)) ((show (40889147.05227931165 : ℝ) ≤ (40889147.056383597511 : ℝ) from by norm_num).trans expPoint241.1)
  have h68 := ib_sq_any (l:=(299.012193414746)) (u:=(307.173828795858)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(149.506096707373)) (u:=(153.586914397929)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-14.684947866492)) (u:=(-14.488544293198)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(134.821148840881)) (u:=(139.098370104731)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(133.983271774371)) (u:=(138.260493038422)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(132.983271774371)) (u:=(137.260493038422)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(87.868887070239)) (u:=(92.146108339289)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(27.969535442354)) (u:=(29.331017257778)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(53.782581291702)) (u:=(55.144063109506)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(54.372920016619)) (u:=(55.734401834438)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.904286061679)) (u:=(3.628466622744)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.904286061679) (3.628466622744) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.904286061679 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell21 {L : ℝ} (hl : (30.375)≤L) (hu : L≤(30.78125)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (30.375) (30.78125) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(922.640625)) (u:=(947.4853515625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(48.947605388439)) (u:=(50.26565907011)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.70953125)) (u:=(-4.647375)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(44.238074138439)) (u:=(45.61828407011)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(45.931074138439)) (u:=(47.31128407011)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(57.877074138439)) (u:=(59.25728407011)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(17.526375)) (u:=(17.76078125)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(40889137.543279306602)) (u:=(51690328.378710907991)) h63 expPoint240.1 expPoint254.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(40889147.052279306602)) (u:=(51690337.887710907991)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(17.526375232455)) (u:=(17.760781434061)) h66 (by norm_num) (expPoint251.2.trans (by norm_num)) ((show (51690337.887710907991 : ℝ) ≤ (51690337.892885307467 : ℝ) from by norm_num).trans expPoint255.1)
  have h68 := ib_sq_any (l:=(307.173828788812)) (u:=(315.445357148486)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(153.586914394406)) (u:=(157.722678574243)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-14.881351446897)) (u:=(-14.6849478628)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(138.705562947509)) (u:=(143.037730711443)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(137.867685880999)) (u:=(142.199853645134)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(136.867685880999)) (u:=(141.199853645134)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(91.753301176867)) (u:=(96.085468946001)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(29.205982854523)) (u:=(30.584954684138)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(55.019028703871)) (u:=(56.398000535866)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(55.609367428788)) (u:=(56.988339260798)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.888734877641)) (u:=(3.647916641322)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.888734877641) (3.647916641322) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.888734877641 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell22 {L : ℝ} (hl : (30.78125)≤L) (hu : L≤(31.1875)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (30.78125) (31.1875) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(947.4853515625)) (u:=(972.66015625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(50.265659069161)) (u:=(51.601223939257)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.7716875)) (u:=(-4.70953125)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(45.493971569161)) (u:=(46.891692689257)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(47.186971569161)) (u:=(48.584692689257)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(59.132971569161)) (u:=(60.530692689257)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(17.76078125)) (u:=(17.9951875)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(51690328.378710900156)) (u:=(65344739.665171242443)) h63 expPoint254.1 expPoint252.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(51690337.887710900156)) (u:=(65344749.174171242443)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(17.76078143386)) (u:=(17.995187645621)) h66 (by norm_num) (expPoint256.2.trans (by norm_num)) ((show (65344749.174171242443 : ℝ) ≤ (65344749.180738257939 : ℝ) from by norm_num).trans expPoint253.1)
  have h68 := ib_sq_any (l:=(315.445357141346)) (u:=(323.826778401111)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(157.722678570673)) (u:=(161.913389200556)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-15.07775503581)) (u:=(-14.881351443157)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(142.644923534863)) (u:=(147.032037757399)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(141.807046468353)) (u:=(146.19416069109)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(140.807046468353)) (u:=(145.19416069109)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(95.692661764221)) (u:=(100.079775991957)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(30.459920274717)) (u:=(31.856382105321)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(56.272966124065)) (u:=(57.669427957049)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(56.863304848982)) (u:=(58.259766681981)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.87320488718)) (u:=(3.667387840275)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.87320488718) (3.667387840275) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.87320488718 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell23 {L : ℝ} (hl : (31.1875)≤L) (hu : L≤(31.59375)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (31.1875) (31.59375) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(972.66015625)) (u:=(998.1650390625)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(51.601223938283)) (u:=(52.954299996805)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.83384375)) (u:=(-4.7716875)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(46.767380188283)) (u:=(48.182612496805)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(48.460380188283)) (u:=(49.875612496805)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(60.406380188283)) (u:=(61.821612496805)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(17.9951875)) (u:=(18.22959375)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(65344739.665171230324)) (u:=(82606072.27381461502)) h63 expPoint252.1 expPoint258.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(65344749.174171230324)) (u:=(82606081.78281461502)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(17.99518764542)) (u:=(18.229593865213)) h66 (by norm_num) (expPoint257.2.trans (by norm_num)) ((show (82606081.78281461502 : ℝ) ≤ (82606081.791108549459 : ℝ) from by norm_num).trans expPoint259.1)
  have h68 := ib_sq_any (l:=(323.826778393876)) (u:=(332.318092490612)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(161.913389196938)) (u:=(166.159046245306)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-15.274158631454)) (u:=(-15.077755032024)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(146.639230565484)) (u:=(151.081291213282)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(145.801353498974)) (u:=(150.243414146973)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(144.801353498974)) (u:=(149.243414146973)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(99.686968794842)) (u:=(104.12902944784)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(31.731347691014)) (u:=(33.145299511993)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(57.544393540362)) (u:=(58.958345363721)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(58.134732265279)) (u:=(59.548684088653)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.85769609963)) (u:=(3.686880231526)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.85769609963) (3.686880231526) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.85769609963 : ℝ) from by norm_num).trans_le hm.1)

private theorem highCell24 {L : ℝ} (hl : (31.59375)≤L) (hu : L≤(32)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  have hL : IB L (31.59375) (32) := ⟨hl,hu⟩
  have h0 := hL
  have h1 := ib_sq_any (l:=(998.1650390625)) (u:=(1024)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(52.954299995805)) (u:=(54.324887242752)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.896)) (u:=(-4.83384375)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(48.058299995805)) (u:=(49.491043492752)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(49.751299995805)) (u:=(51.184043492752)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(61.697299995805)) (u:=(63.130043492752)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_point (0.577 : ℝ)
  have h63 := ib_mul (l:=(18.22959375)) (u:=(18.464)) h62 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_exp (l:=(82606072.273814596312)) (u:=(104427123.154394486574)) h63 expPoint258.1 expPoint186.2
  have h65 := ib_point (9.509 : ℝ)
  have h66 := ib_add (l:=(82606081.782814596312)) (u:=(104427132.663394486574)) h64 h65 (by norm_num) (by norm_num)
  have h67 := ib_log (l:=(18.229593865012)) (u:=(18.464000091159)) h66 (by norm_num) (expPoint260.2.trans (by norm_num)) ((show (104427132.663394486574 : ℝ) ≤ (104427132.673867011305 : ℝ) from by norm_num).trans expPoint188.1)
  have h68 := ib_sq_any (l:=(332.318092483283)) (u:=(340.91929936632)) h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h69 := ib_div (l:=(166.159046241641)) (u:=(170.45964968316)) (i:=(0.5)) (j:=(0.5)) h68 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_mul (l:=(-15.470562232421)) (u:=(-15.27415862762)) h22 h67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h71 := ib_add (l:=(150.68848400922)) (u:=(155.18549105554)) h69 h70 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(149.85060694271)) (u:=(154.347613989231)) h71 h22 (by norm_num) (by norm_num)
  have h73 := ib_sub (l:=(148.85060694271)) (u:=(153.347613989231)) h72 h7 (by norm_num) (by norm_num)
  have h74 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h75 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h74 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h76 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h75 (by norm_num) (by norm_num)
  have h77 := ib_sub (l:=(103.736222238578)) (u:=(108.233229290098)) h73 h76 (by norm_num) (by norm_num)
  have h78 := ib_div (l:=(33.020265093816)) (u:=(34.451706896658)) (i:=(0.318309886183)) (j:=(0.318309886184)) h77 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h79 := ib_add (l:=(58.833310943164)) (u:=(60.264752748386)) h61 h78 (by norm_num) (by norm_num)
  have h80 := ib_point (3 : ℝ)
  have h81 := ib_point (0.022 : ℝ)
  have h82 := ib_mul (l:=(0.066)) (u:=(0.066)) h80 h81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h83 := ib_point (0.54 : ℝ)
  have h84 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h85 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h84 h19 (by norm_num) (by norm_num)
  have h86 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h83 h85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h87 := ib_point (2.1 : ℝ)
  have h88 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h86 h87 (by norm_num) (by norm_num)
  have h89 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h82 h88 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_add (l:=(59.423649668081)) (u:=(60.855091473318)) h79 h89 (by norm_num) (by norm_num)
  have h91 := ib_sub (l:=(0.842208522487)) (u:=(3.706393824671)) h17 h90 (by norm_num) (by norm_num)
  have hm : IB (lemma30Target L 1-narrowHighBudget 1 (epCutoff L)) (0.842208522487) (3.706393824671) := by
    convert h91 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact sub_pos.mp ((show 0<(0.842208522487 : ℝ) from by norm_num).trans_le hm.1)

private theorem lowCompact {L : ℝ} (hl : (0.69314718)≤L) (hu : L≤(20)) :
    narrowLowBudget 1 (epCutoff L)<lemma30Target L 1 := by
  by_cases hs0 : L≤(10.34657359)
  ·
    by_cases hs1 : L≤(5.519860385)
    ·
      exact lowCell0 hl hs1
    ·
      by_cases hs2 : L≤(7.9332169875)
      ·
        exact lowCell1 (le_of_lt (lt_of_not_ge hs1)) hs2
      ·
        exact lowCell2 (le_of_lt (lt_of_not_ge hs2)) hs0
  ·
    by_cases hs3 : L≤(15.173286795)
    ·
      by_cases hs4 : L≤(12.7599301925)
      ·
        by_cases hs5 : L≤(11.55325189125)
        ·
          exact lowCell3 (le_of_lt (lt_of_not_ge hs0)) hs5
        ·
          exact lowCell4 (le_of_lt (lt_of_not_ge hs5)) hs4
      ·
        by_cases hs6 : L≤(13.96660849375)
        ·
          exact lowCell5 (le_of_lt (lt_of_not_ge hs4)) hs6
        ·
          by_cases hs7 : L≤(14.569947644375)
          ·
            exact lowCell6 (le_of_lt (lt_of_not_ge hs6)) hs7
          ·
            exact lowCell7 (le_of_lt (lt_of_not_ge hs7)) hs3
    ·
      by_cases hs8 : L≤(17.5866433975)
      ·
        by_cases hs9 : L≤(16.37996509625)
        ·
          by_cases hs10 : L≤(15.776625945625)
          ·
            exact lowCell8 (le_of_lt (lt_of_not_ge hs3)) hs10
          ·
            exact lowCell9 (le_of_lt (lt_of_not_ge hs10)) hs9
        ·
          by_cases hs11 : L≤(16.983304246875)
          ·
            exact lowCell10 (le_of_lt (lt_of_not_ge hs9)) hs11
          ·
            exact lowCell11 (le_of_lt (lt_of_not_ge hs11)) hs8
      ·
        by_cases hs12 : L≤(18.79332169875)
        ·
          by_cases hs13 : L≤(18.189982548125)
          ·
            by_cases hs14 : L≤(17.888312972812)
            ·
              exact lowCell12 (le_of_lt (lt_of_not_ge hs8)) hs14
            ·
              exact lowCell13 (le_of_lt (lt_of_not_ge hs14)) hs13
          ·
            by_cases hs15 : L≤(18.491652123437)
            ·
              exact lowCell14 (le_of_lt (lt_of_not_ge hs13)) hs15
            ·
              exact lowCell15 (le_of_lt (lt_of_not_ge hs15)) hs12
        ·
          by_cases hs16 : L≤(19.396660849375)
          ·
            by_cases hs17 : L≤(19.094991274062)
            ·
              exact lowCell16 (le_of_lt (lt_of_not_ge hs12)) hs17
            ·
              exact lowCell17 (le_of_lt (lt_of_not_ge hs17)) hs16
          ·
            by_cases hs18 : L≤(19.698330424687)
            ·
              by_cases hs19 : L≤(19.547495637031)
              ·
                exact lowCell18 (le_of_lt (lt_of_not_ge hs16)) hs19
              ·
                exact lowCell19 (le_of_lt (lt_of_not_ge hs19)) hs18
            ·
              by_cases hs20 : L≤(19.849165212343)
              ·
                exact lowCell20 (le_of_lt (lt_of_not_ge hs18)) hs20
              ·
                exact lowCell21 (le_of_lt (lt_of_not_ge hs20)) hu

private theorem highCompact {L : ℝ} (hl : (19)≤L) (hu : L≤(32)) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  by_cases hs0 : L≤(25.5)
  ·
    by_cases hs1 : L≤(22.25)
    ·
      by_cases hs2 : L≤(20.625)
      ·
        by_cases hs3 : L≤(19.8125)
        ·
          exact highCell0 hl hs3
        ·
          exact highCell1 (le_of_lt (lt_of_not_ge hs3)) hs2
      ·
        by_cases hs4 : L≤(21.4375)
        ·
          exact highCell2 (le_of_lt (lt_of_not_ge hs2)) hs4
        ·
          exact highCell3 (le_of_lt (lt_of_not_ge hs4)) hs1
    ·
      by_cases hs5 : L≤(23.875)
      ·
        by_cases hs6 : L≤(23.0625)
        ·
          exact highCell4 (le_of_lt (lt_of_not_ge hs1)) hs6
        ·
          exact highCell5 (le_of_lt (lt_of_not_ge hs6)) hs5
      ·
        by_cases hs7 : L≤(24.6875)
        ·
          exact highCell6 (le_of_lt (lt_of_not_ge hs5)) hs7
        ·
          by_cases hs8 : L≤(25.09375)
          ·
            exact highCell7 (le_of_lt (lt_of_not_ge hs7)) hs8
          ·
            exact highCell8 (le_of_lt (lt_of_not_ge hs8)) hs0
  ·
    by_cases hs9 : L≤(28.75)
    ·
      by_cases hs10 : L≤(27.125)
      ·
        by_cases hs11 : L≤(26.3125)
        ·
          by_cases hs12 : L≤(25.90625)
          ·
            exact highCell9 (le_of_lt (lt_of_not_ge hs0)) hs12
          ·
            exact highCell10 (le_of_lt (lt_of_not_ge hs12)) hs11
        ·
          by_cases hs13 : L≤(26.71875)
          ·
            exact highCell11 (le_of_lt (lt_of_not_ge hs11)) hs13
          ·
            exact highCell12 (le_of_lt (lt_of_not_ge hs13)) hs10
      ·
        by_cases hs14 : L≤(27.9375)
        ·
          by_cases hs15 : L≤(27.53125)
          ·
            exact highCell13 (le_of_lt (lt_of_not_ge hs10)) hs15
          ·
            exact highCell14 (le_of_lt (lt_of_not_ge hs15)) hs14
        ·
          by_cases hs16 : L≤(28.34375)
          ·
            exact highCell15 (le_of_lt (lt_of_not_ge hs14)) hs16
          ·
            exact highCell16 (le_of_lt (lt_of_not_ge hs16)) hs9
    ·
      by_cases hs17 : L≤(30.375)
      ·
        by_cases hs18 : L≤(29.5625)
        ·
          by_cases hs19 : L≤(29.15625)
          ·
            exact highCell17 (le_of_lt (lt_of_not_ge hs9)) hs19
          ·
            exact highCell18 (le_of_lt (lt_of_not_ge hs19)) hs18
        ·
          by_cases hs20 : L≤(29.96875)
          ·
            exact highCell19 (le_of_lt (lt_of_not_ge hs18)) hs20
          ·
            exact highCell20 (le_of_lt (lt_of_not_ge hs20)) hs17
      ·
        by_cases hs21 : L≤(31.1875)
        ·
          by_cases hs22 : L≤(30.78125)
          ·
            exact highCell21 (le_of_lt (lt_of_not_ge hs17)) hs22
          ·
            exact highCell22 (le_of_lt (lt_of_not_ge hs22)) hs21
        ·
          by_cases hs23 : L≤(31.59375)
          ·
            exact highCell23 (le_of_lt (lt_of_not_ge hs21)) hs23
          ·
            exact highCell24 (le_of_lt (lt_of_not_ge hs23)) hu

private theorem lowSlopeBase : 0<lowSlope 0.69314718 := by
  have h0 := ib_point (0.184 : ℝ)
  have h1 := ib_point (0.69314718 : ℝ)
  have h2 := ib_mul (l:=(0.12753908112)) (u:=(0.12753908112)) h0 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := ib_point (1.693 : ℝ)
  have h4 := ib_add (l:=(1.82053908112)) (u:=(1.82053908112)) h2 h3 (by norm_num) (by norm_num)
  have h5 := ib_point (0.402 : ℝ)
  have h6 := ib_sub (l:=(1.41853908112)) (u:=(1.41853908112)) h4 h5 (by norm_num) (by norm_num)
  have h7 := ib_point (0.577 : ℝ)
  have h8 := ib_mul (l:=(0.39994592286)) (u:=(0.39994592286)) h7 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_exp (l:=(1.491744026209)) (u:=(1.49174402621)) h8 expPoint4.1 expPoint4.2
  have h10 := ib_point (9.509 : ℝ)
  have h11 := ib_add (l:=(11.000744026209)) (u:=(11.00074402621)) h9 h10 (by norm_num) (by norm_num)
  have h12 := ib_log (l:=(2.397962909157)) (u:=(2.397962909358)) h11 (by norm_num) (expPoint6.2.trans (by norm_num)) ((show (11.00074402621 : ℝ) ≤ (11.000744027317 : ℝ) from by norm_num).trans expPoint261.1)
  have h13 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h14 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h13 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h15 := ib_sub (l:=(2.828745825149)) (u:=(2.828745825551)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_pi
  have h17 := ib_div (l:=(0.900417761643)) (u:=(0.900417761775)) (i:=(0.318309886183)) (j:=(0.318309886184)) h15 h16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 := ib_sub (l:=(0.518121319345)) (u:=(0.518121319477)) h6 h17 (by norm_num) (by norm_num)
  have h19 := ib_point (0.5 : ℝ)
  have h20 := ib_sub (l:=(0.018121319345)) (u:=(0.018121319477)) h18 h19 (by norm_num) (by norm_num)
  have hm : IB (lowSlope 0.69314718) (0.018121319345) (0.018121319477) := by
    convert h20 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact ((show 0<(0.018121319345 : ℝ) from by norm_num).trans_le hm.1)

private theorem highSlopeBase : 0<highSlope 19 := by
  have h0 := ib_point (0.184 : ℝ)
  have h1 := ib_point (19 : ℝ)
  have h2 := ib_mul (l:=(3.496)) (u:=(3.496)) h0 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := ib_point (1.693 : ℝ)
  have h4 := ib_add (l:=(5.189)) (u:=(5.189)) h2 h3 (by norm_num) (by norm_num)
  have h5 := ib_point (0.402 : ℝ)
  have h6 := ib_sub (l:=(4.787)) (u:=(4.787)) h4 h5 (by norm_num) (by norm_num)
  have h7 := ib_point (0.577 : ℝ)
  have h8 := ib_mul (l:=(10.963)) (u:=(10.963)) h7 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_exp (l:=(57699.28149544338)) (u:=(57699.281495443381)) h8 expPoint185.1 expPoint185.2
  have h10 := ib_point (9.509 : ℝ)
  have h11 := ib_add (l:=(57708.79049544338)) (u:=(57708.790495443381)) h9 h10 (by norm_num) (by norm_num)
  have h12 := ib_log (l:=(10.963164789066)) (u:=(10.963164789267)) h11 (by norm_num) (expPoint187.2.trans (by norm_num)) ((show (57708.790495443381 : ℝ) ≤ (57708.790501216968 : ℝ) from by norm_num).trans expPoint262.1)
  have h13 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h14 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h13 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h15 := ib_sub (l:=(11.393947705058)) (u:=(11.39394770546)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (1 : ℝ)
  have h17 := ib_add (l:=(12.393947705058)) (u:=(12.39394770546)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_pi
  have h19 := ib_div (l:=(3.945116083355)) (u:=(3.945116083496)) (i:=(0.318309886183)) (j:=(0.318309886184)) h17 h18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 := ib_sub (l:=(0.841883916504)) (u:=(0.841883916645)) h6 h19 (by norm_num) (by norm_num)
  have h21 := ib_point (3 : ℝ)
  have h22 := ib_point (0.022 : ℝ)
  have h23 := ib_mul (l:=(0.066)) (u:=(0.066)) h21 h22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h24 := ib_point (0.54 : ℝ)
  have h25 := ib_mul (l:=(0.03564)) (u:=(0.03564)) h23 h24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h26 := ib_sub (l:=(0.806243916504)) (u:=(0.806243916645)) h20 h25 (by norm_num) (by norm_num)
  have hm : IB (highSlope 19) (0.806243916504) (0.806243916645) := by
    convert h26 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact ((show 0<(0.806243916504 : ℝ) from by norm_num).trans_le hm.1)

private theorem cutoff19 : 0<100000-epCutoff 19 := by
  have h0 := ib_point (100000 : ℝ)
  have h1 := ib_point (0.577 : ℝ)
  have h2 := ib_point (19 : ℝ)
  have h3 := ib_mul (l:=(10.963)) (u:=(10.963)) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := ib_exp (l:=(57699.28149544338)) (u:=(57699.281495443381)) h3 expPoint185.1 expPoint185.2
  have h5 := ib_point (9.509 : ℝ)
  have h6 := ib_add (l:=(57708.79049544338)) (u:=(57708.790495443381)) h4 h5 (by norm_num) (by norm_num)
  have h7 := ib_sub (l:=(42291.209504556619)) (u:=(42291.20950455662)) h0 h6 (by norm_num) (by norm_num)
  have hm : IB (100000-epCutoff 19) (42291.209504556619) (42291.20950455662) := by
    convert h7 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact ((show 0<(42291.209504556619 : ℝ) from by norm_num).trans_le hm.1)

private theorem cutoff20 : 0<epCutoff 20-100000 := by
  have h0 := ib_point (0.577 : ℝ)
  have h1 := ib_point (20 : ℝ)
  have h2 := ib_mul (l:=(11.54)) (u:=(11.54)) h0 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := ib_exp (l:=(102744.438050708147)) (u:=(102744.438050708148)) h2 expPoint5.1 expPoint5.2
  have h4 := ib_point (9.509 : ℝ)
  have h5 := ib_add (l:=(102753.947050708147)) (u:=(102753.947050708148)) h3 h4 (by norm_num) (by norm_num)
  have h6 := ib_point (100000 : ℝ)
  have h7 := ib_sub (l:=(2753.947050708147)) (u:=(2753.947050708148)) h5 h6 (by norm_num) (by norm_num)
  have hm : IB (epCutoff 20-100000) (2753.947050708147) (2753.947050708148) := by
    convert h7 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact ((show 0<(2753.947050708147 : ℝ) from by norm_num).trans_le hm.1)

private theorem tailExp : 0<Real.exp (0.577*32)-9509 := by
  have h0 := ib_point (0.577 : ℝ)
  have h1 := ib_point (32 : ℝ)
  have h2 := ib_mul (l:=(18.464)) (u:=(18.464)) h0 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := ib_exp (l:=(104427123.154394457786)) (u:=(104427123.154394486574)) h2 expPoint186.1 expPoint186.2
  have h4 := ib_point (9509 : ℝ)
  have h5 := ib_sub (l:=(104417614.154394457786)) (u:=(104417614.154394486574)) h3 h4 (by norm_num) (by norm_num)
  have hm : IB (Real.exp (0.577*32)-9509) (104417614.154394457786) (104417614.154394486574) := by
    convert h5 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact ((show 0<(104417614.154394457786 : ℝ) from by norm_num).trans_le hm.1)

private theorem log2pi_lt2 : 0<2-Real.log (2*Real.pi) := by
  have h0 := ib_point (2 : ℝ)
  have h1 := ib_pi
  have h2 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h0 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h2 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h4 := ib_sub (l:=(0.16212293349)) (u:=(0.162122933691)) h0 h3 (by norm_num) (by norm_num)
  have hm : IB (2-Real.log (2*Real.pi)) (0.16212293349) (0.162122933691) := by
    convert h4 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact ((show 0<(0.16212293349 : ℝ) from by norm_num).trans_le hm.1)

private theorem tailZ0 : 0<tailC0 := by
  have h0 := ib_point (32 : ℝ)
  have h1 := ib_sq_any (l:=(1024)) (u:=(1024)) h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ib_point (6 : ℝ)
  have h3 := ib_pi
  have h4 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_div (l:=(54.324887241728)) (u:=(54.324887242752)) (i:=(0.053051647697)) (j:=(0.053051647698)) h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_point (0.184 : ℝ)
  have h7 := ib_point (1 : ℝ)
  have h8 := ib_mul (l:=(0.184)) (u:=(0.184)) h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_point (0.337 : ℝ)
  have h10 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h8 h9 (by norm_num) (by norm_num)
  have h11 := ib_mul (l:=(-4.896)) (u:=(-4.896)) h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := ib_add (l:=(49.428887241728)) (u:=(49.428887242752)) h5 h11 (by norm_num) (by norm_num)
  have h13 := ib_point (1.693 : ℝ)
  have h14 := ib_mul (l:=(1.693)) (u:=(1.693)) h13 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := ib_add (l:=(51.121887241728)) (u:=(51.121887242752)) h12 h14 (by norm_num) (by norm_num)
  have h16 := ib_point (11.946 : ℝ)
  have h17 := ib_add (l:=(63.067887241728)) (u:=(63.067887242752)) h15 h16 (by norm_num) (by norm_num)
  have h18 := ib_point (0.402 : ℝ)
  have h19 := ib_point (2 : ℝ)
  have h20 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h19 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h20 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h22 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h7 h21 (by norm_num) (by norm_num)
  have h23 := (show IB b 0.65 0.65 from by norm_num [IB,b])
  have h24 := ib_point (1.5 : ℝ)
  have h25 := ib_add (l:=(2.15)) (u:=(2.15)) h23 h24 (by norm_num) (by norm_num)
  have h26 := ib_log (l:=(0.765467842039)) (u:=(0.76546784224)) h25 (by norm_num) (expPoint2.2.trans (by norm_num)) ((show (2.15 : ℝ) ≤ (2.150000000215 : ℝ) from by norm_num).trans expPoint3.1)
  have h27 := ib_add (l:=(-0.072409224471)) (u:=(-0.072409224069)) h22 h26 (by norm_num) (by norm_num)
  have h28 := ib_point (0.5 : ℝ)
  have h29 := ib_sub (l:=(0.15)) (u:=(0.15)) h23 h28 (by norm_num) (by norm_num)
  have h30 := ib_div (l:=(13.333333333332)) (u:=(13.333333333334)) (i:=(6.666666666666)) (j:=(6.666666666667)) h19 h29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 := ib_add (l:=(13.260924108861)) (u:=(13.260924109265)) h27 h30 (by norm_num) (by norm_num)
  have h32 := ib_mul (l:=(5.330891491762)) (u:=(5.330891491925)) h18 h31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 := ib_point (100000 : ℝ)
  have h34 := ib_log (l:=(11.51292546487)) (u:=(11.512925465071)) h33 (by norm_num) (expPoint181.2.trans (by norm_num)) ((show (100000 : ℝ) ≤ (100000.000010077157 : ℝ) from by norm_num).trans expPoint182.1)
  have h35 := ib_mul (l:=(-9.646416215622)) (u:=(-9.646416213139)) h22 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h36 := ib_sq_any (l:=(132.547452759652)) (u:=(132.547452764281)) h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 := ib_div (l:=(66.273726379826)) (u:=(66.273726382141)) (i:=(0.5)) (j:=(0.5)) h36 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h38 := ib_add (l:=(56.627310164204)) (u:=(56.627310169002)) h35 h37 (by norm_num) (by norm_num)
  have h39 := ib_div (l:=(0.000015)) (u:=(0.000015)) (i:=(0.00001)) (j:=(0.00001)) h24 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := ib_sub (l:=(56.627295164204)) (u:=(56.627295169002)) h38 h39 (by norm_num) (by norm_num)
  have h41 := ib_point (4 : ℝ)
  have h42 := ib_div (l:=(0.00001)) (u:=(0.00001)) (i:=(0.00001)) (j:=(0.00001)) h7 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h43 := ib_sub (l:=(1.99999)) (u:=(1.99999)) h19 h42 (by norm_num) (by norm_num)
  have h44 := ib_log (l:=(0.693142180447)) (u:=(0.693142180648)) h43 (by norm_num) (expPoint183.2.trans (by norm_num)) ((show (1.99999 : ℝ) ≤ (1.999990000201 : ℝ) from by norm_num).trans expPoint184.1)
  have h45 := ib_mul (l:=(2.772568721788)) (u:=(2.772568722592)) h41 h44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h46 := ib_add (l:=(59.399863885992)) (u:=(59.399863891594)) h40 h45 (by norm_num) (by norm_num)
  have h47 := ib_log (l:=(-0.430782916193)) (u:=(-0.430782915992)) h23 (by norm_num) (expPoint10.2.trans (by norm_num)) ((show (0.65 : ℝ) ≤ (0.650000000065 : ℝ) from by norm_num).trans expPoint11.1)
  have h48 := ib_mul (l:=(0.360943125867)) (u:=(0.360943126123)) h22 h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h49 := ib_sq_any (l:=(0.18557392071)) (u:=(0.185573920884)) h47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := ib_div (l:=(0.092786960355)) (u:=(0.092786960442)) (i:=(0.5)) (j:=(0.5)) h49 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h51 := ib_add (l:=(0.453730086222)) (u:=(0.453730086565)) h48 h50 (by norm_num) (by norm_num)
  have h52 := ib_div (l:=(2.307692307691)) (u:=(2.307692307693)) (i:=(1.538461538461)) (j:=(1.538461538462)) h24 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h53 := ib_sub (l:=(-1.853962221471)) (u:=(-1.853962221126)) h51 h52 (by norm_num) (by norm_num)
  have h54 := ib_div (l:=(1.538461538461)) (u:=(1.538461538462)) (i:=(1.538461538461)) (j:=(1.538461538462)) h7 h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := ib_sub (l:=(0.461538461538)) (u:=(0.461538461539)) h19 h54 (by norm_num) (by norm_num)
  have h56 := ib_log (l:=(-0.773189888335)) (u:=(-0.773189888132)) h55 (by norm_num) (expPoint12.2.trans (by norm_num)) ((show (0.461538461539 : ℝ) ≤ (0.461538461585 : ℝ) from by norm_num).trans expPoint13.1)
  have h57 := ib_mul (l:=(-3.09275955334)) (u:=(-3.092759552528)) h41 h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h58 := ib_add (l:=(-4.946721774811)) (u:=(-4.946721773654)) h53 h57 (by norm_num) (by norm_num)
  have h59 := ib_sub (l:=(64.346585659646)) (u:=(64.346585666405)) h46 h58 (by norm_num) (by norm_num)
  have h60 := ib_div (l:=(20.482154357586)) (u:=(20.482154359803)) (i:=(0.318309886183)) (j:=(0.318309886184)) h59 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h61 := ib_add (l:=(25.813045849348)) (u:=(25.813045851728)) h32 h60 (by norm_num) (by norm_num)
  have h62 := ib_sub (l:=(-1.83787706651)) (u:=(-1.837877066309)) h22 h7 (by norm_num) (by norm_num)
  have h63 := ib_mul (l:=(-21.159341680693)) (u:=(-21.159341678009)) h62 h34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := ib_add (l:=(45.114384699133)) (u:=(45.114384704132)) h37 h63 (by norm_num) (by norm_num)
  have h65 := ib_div (l:=(14.360354658797)) (u:=(14.360354660434)) (i:=(0.318309886183)) (j:=(0.318309886184)) h64 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h66 := ib_sub (l:=(11.452691188914)) (u:=(11.452691192931)) h61 h65 (by norm_num) (by norm_num)
  have h67 := ib_point (3 : ℝ)
  have h68 := ib_point (0.022 : ℝ)
  have h69 := ib_mul (l:=(0.066)) (u:=(0.066)) h67 h68 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := ib_point (0.54 : ℝ)
  have h71 := ib_add (l:=(10.67504839836)) (u:=(10.675048398762)) h22 h34 (by norm_num) (by norm_num)
  have h72 := ib_add (l:=(12.67504839836)) (u:=(12.675048398762)) h71 h19 (by norm_num) (by norm_num)
  have h73 := ib_mul (l:=(6.844526135114)) (u:=(6.844526135332)) h70 h72 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h74 := ib_point (2.1 : ℝ)
  have h75 := ib_add (l:=(8.944526135114)) (u:=(8.944526135332)) h73 h74 (by norm_num) (by norm_num)
  have h76 := ib_mul (l:=(0.590338724917)) (u:=(0.590338724932)) h69 h75 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h77 := ib_add (l:=(12.043029913831)) (u:=(12.043029917863)) h66 h76 (by norm_num) (by norm_num)
  have h78 := ib_sub (l:=(51.024857323865)) (u:=(51.024857328921)) h17 h77 (by norm_num) (by norm_num)
  have h79 := ib_point (0.577 : ℝ)
  have h80 := ib_mul (l:=(18.464)) (u:=(18.464)) h79 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h81 := ib_point (0.001 : ℝ)
  have h82 := ib_add (l:=(18.465)) (u:=(18.465)) h80 h81 (by norm_num) (by norm_num)
  have h83 := ib_sq_any (l:=(340.956225)) (u:=(340.956225)) h82 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h84 := ib_div (l:=(170.4781125)) (u:=(170.4781125)) (i:=(0.5)) (j:=(0.5)) h83 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h85 := ib_mul (l:=(-15.471400033108)) (u:=(-15.471400029395)) h22 h82 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h86 := ib_add (l:=(155.006712466892)) (u:=(155.006712470605)) h84 h85 (by norm_num) (by norm_num)
  have h87 := ib_add (l:=(154.168835400382)) (u:=(154.168835404296)) h86 h22 (by norm_num) (by norm_num)
  have h88 := ib_sub (l:=(153.168835400382)) (u:=(153.168835404296)) h87 h7 (by norm_num) (by norm_num)
  have h89 := ib_div (l:=(48.755154563078)) (u:=(48.755154564478)) (i:=(0.318309886183)) (j:=(0.318309886184)) h88 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := ib_sub (l:=(2.269702759387)) (u:=(2.269702765843)) h78 h89 (by norm_num) (by norm_num)
  have hm : IB (tailC0) (2.269702759387) (2.269702765843) := by
    convert h90 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact ((show 0<(2.269702759387 : ℝ) from by norm_num).trans_le hm.1)

private theorem tailZ1 : 0<tailC1 := by
  have h0 := ib_point (2 : ℝ)
  have h1 := ib_point (32 : ℝ)
  have h2 := ib_mul (l:=(64)) (u:=(64)) h0 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := ib_point (6 : ℝ)
  have h4 := ib_pi
  have h5 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := ib_div (l:=(3.395305452608)) (u:=(3.395305452672)) (i:=(0.053051647697)) (j:=(0.053051647698)) h2 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := ib_point (0.184 : ℝ)
  have h8 := ib_point (0.337 : ℝ)
  have h9 := ib_sub (l:=(-0.153)) (u:=(-0.153)) h7 h8 (by norm_num) (by norm_num)
  have h10 := ib_add (l:=(3.242305452608)) (u:=(3.242305452672)) h6 h9 (by norm_num) (by norm_num)
  have h11 := ib_point (0.577 : ℝ)
  have h12 := ib_mul (l:=(18.464)) (u:=(18.464)) h11 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 := ib_point (0.001 : ℝ)
  have h14 := ib_add (l:=(18.465)) (u:=(18.465)) h12 h13 (by norm_num) (by norm_num)
  have h15 := ib_point (1 : ℝ)
  have h16 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h0 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h17 := ib_log (l:=(1.837877066309)) (u:=(1.83787706651)) h16 (by norm_num) (expPoint0.2.trans (by norm_num)) ((show (6.28318530718 : ℝ) ≤ (6.283185307812 : ℝ) from by norm_num).trans expPoint1.1)
  have h18 := ib_sub (l:=(-0.83787706651)) (u:=(-0.837877066309)) h15 h17 (by norm_num) (by norm_num)
  have h19 := ib_add (l:=(17.62712293349)) (u:=(17.627122933691)) h14 h18 (by norm_num) (by norm_num)
  have h20 := ib_mul (l:=(10.170849932623)) (u:=(10.17084993274)) h11 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 := ib_div (l:=(3.237482084437)) (u:=(3.237482084486)) (i:=(0.318309886183)) (j:=(0.318309886184)) h20 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h22 := ib_sub (l:=(0.004823368122)) (u:=(0.004823368235)) h10 h21 (by norm_num) (by norm_num)
  have hm : IB (tailC1) (0.004823368122) (0.004823368235) := by
    convert h22 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact ((show 0<(0.004823368122 : ℝ) from by norm_num).trans_le hm.1)

private theorem tailZ2 : 0<tailC2 := by
  have h0 := ib_point (1 : ℝ)
  have h1 := ib_point (6 : ℝ)
  have h2 := ib_pi
  have h3 := ib_mul (l:=(18.849555921534)) (u:=(18.84955592154)) h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := ib_div (l:=(0.053051647697)) (u:=(0.053051647698)) (i:=(0.053051647697)) (j:=(0.053051647698)) h0 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := ib_point (0.577 : ℝ)
  have h6 := ib_sq_any (l:=(0.332929)) (u:=(0.332929)) h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := ib_point (2 : ℝ)
  have h8 := ib_mul (l:=(6.283185307178)) (u:=(6.28318530718)) h7 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := ib_div (l:=(0.052987296048)) (u:=(0.052987296049)) (i:=(0.159154943091)) (j:=(0.159154943092)) h6 h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := ib_sub (l:=(0.000064351648)) (u:=(0.00006435165)) h4 h9 (by norm_num) (by norm_num)
  have hm : IB (tailC2) (0.000064351648) (0.00006435165) := by
    convert h10 using 1 <;> simp only [lemma30Target, narrowLowBudget, narrowHighBudget, realWidthBudget, realWidthPrimitive, epCutoff, lowSlope, highSlope, tailC0, tailC1, tailC2, tailBase] <;> ring
  exact ((show 0<(0.000064351648 : ℝ) from by norm_num).trans_le hm.1)


private theorem epCutoff_pos (L : ℝ) : 0<epCutoff L := by
  unfold epCutoff
  positivity

private theorem epCutoff_mono : Monotone epCutoff := by
  intro a b h
  unfold epCutoff
  exact add_le_add_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by norm_num))) _

private theorem logCutoff_increment {L M : ℝ} (h : M≤L) :
    Real.log (epCutoff L)≤Real.log (epCutoff M)+0.577*(L-M) := by
  have he : 1≤Real.exp (0.577*(L-M)) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
  have hpay := mul_le_mul_of_nonneg_left he (show (0:ℝ)≤9.509 by norm_num)
  have H : epCutoff L≤epCutoff M*Real.exp (0.577*(L-M)) := by
    unfold epCutoff
    have hr : Real.exp (0.577*L)=
        Real.exp (0.577*M)*Real.exp (0.577*(L-M)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hr]
    nlinarith
  have hh := Real.log_le_log (epCutoff_pos L) H
  rwa [Real.log_mul (epCutoff_pos M).ne' (Real.exp_pos _).ne',Real.log_exp] at hh

private theorem slopeIncrement {L M : ℝ} (h : M≤L) :
    (Real.log (epCutoff L)-Real.log (epCutoff M))/Real.pi≤0.184*(L-M) := by
  have hc : (0.577:ℝ)/Real.pi≤0.184 :=
    (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_d2])
  calc
    _ ≤ (0.577*(L-M))/Real.pi :=
      div_le_div_of_nonneg_right (by linarith [logCutoff_increment h]) Real.pi_pos.le
    _ = (0.577/Real.pi)*(L-M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h)

private theorem lowSlope_mono : Monotone lowSlope := by
  intro a b hab
  have h := slopeIncrement hab
  unfold lowSlope
  ring_nf at h ⊢
  linarith

private theorem highSlope_mono : Monotone highSlope := by
  intro a b hab
  have h := slopeIncrement hab
  unfold highSlope
  ring_nf at h ⊢
  linarith

private theorem low_affine (L Q : ℝ) :
    lemma30Target L Q-narrowLowBudget Q (epCutoff L) =
    lemma30Target L 1-narrowLowBudget 1 (epCutoff L)+(Q-1)*lowSlope L := by
  unfold lemma30Target narrowLowBudget realWidthBudget realWidthPrimitive lowSlope
  ring

private theorem high_affine (L Q : ℝ) :
    lemma30Target L Q-narrowHighBudget Q (epCutoff L) =
    lemma30Target L 1-narrowHighBudget 1 (epCutoff L)+(Q-1)*highSlope L := by
  unfold lemma30Target narrowHighBudget realWidthBudget realWidthPrimitive highSlope
  ring

private theorem tail_log_bounds {L : ℝ} (hL : 32≤L) :
    0.577*L≤Real.log (epCutoff L) ∧ Real.log (epCutoff L)≤0.577*L+0.001 := by
  have hE : 9509<Real.exp (0.577*L) :=
    (sub_pos.mp tailExp).trans_le (Real.exp_le_exp.mpr (by linarith))
  have hE0 := Real.exp_pos (0.577*L)
  have hratio : 9.509/Real.exp (0.577*L)≤0.001 :=
    (div_le_iff₀ hE0).2 (by linarith)
  have hlow := Real.log_le_log hE0
    (show Real.exp (0.577*L)≤epCutoff L by unfold epCutoff; linarith)
  rw [Real.log_exp] at hlow
  refine ⟨hlow,?_⟩
  have hfact : epCutoff L=Real.exp (0.577*L)*(1+9.509/Real.exp (0.577*L)) := by
    unfold epCutoff
    field_simp [hE0.ne'] <;> ring
  rw [hfact,Real.log_mul hE0.ne' (by positivity),Real.log_exp]
  have hh := Real.log_one_add_le_self (x:=9.509/Real.exp (0.577*L)) (by positivity)
  linarith

private theorem highTail {L : ℝ} (hL : 32≤L) :
    narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
  let u := Real.log (epCutoff L)
  let v := 0.577*L+0.001
  let K := 1-Real.log (2*Real.pi)
  obtain ⟨hl,hu⟩ := tail_log_bounds hL
  have hplus : 0≤v+u+2*K := by
    have hD := log2pi_lt2
    dsimp [u,v,K]
    linarith
  have hquad : u^2/2+K*u+K-1≤v^2/2+K*v+K-1 := by
    have hnon : 0≤v-u := sub_nonneg.mpr hu
    nlinarith [mul_nonneg hnon hplus]
  have hb : narrowHighBudget 1 (epCutoff L)=
      tailBase+(u^2/2+K*u+K-1)/Real.pi := by
    unfold narrowHighBudget tailBase
    dsimp [u,K]
    ring
  have hupper : narrowHighBudget 1 (epCutoff L)≤
      tailBase+(v^2/2+K*v+K-1)/Real.pi := by
    rw [hb]
    exact add_le_add_left (div_le_div_of_nonneg_right hquad Real.pi_pos.le) _
  have he : lemma30Target L 1-
      (tailBase+(v^2/2+K*v+K-1)/Real.pi)=
      tailC0+tailC1*(L-32)+tailC2*(L-32)^2 := by
    unfold lemma30Target tailC0 tailC1 tailC2
    dsimp [v,K]
    ring
  have hpos : 0<tailC0+tailC1*(L-32)+tailC2*(L-32)^2 :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg tailZ0 (mul_nonneg tailZ1.le (sub_nonneg.mpr hL)))
      (mul_nonneg tailZ2.le (sq_nonneg _))
  linarith

theorem lemma30_scalar {L Q : ℝ} (hL : Real.log 2≤L) (hQ : 1≤Q) :
    (if epCutoff L≤100000 then narrowLowBudget Q (epCutoff L)
      else narrowHighBudget Q (epCutoff L)) < lemma30Target L Q := by
  have hl0 : (0.69314718:ℝ)≤L := by linarith [Real.log_two_gt_d9]
  have hQ0 : 0≤Q-1 := sub_nonneg.mpr hQ
  by_cases h : epCutoff L≤100000
  · rw [if_pos h]
    have h20 : L≤20 := by
      by_contra! hc
      have hm := epCutoff_mono hc.le
      linarith [cutoff20]
    have hbase := lowCompact hl0 h20
    have hs : 0≤lowSlope L := lowSlopeBase.le.trans (lowSlope_mono hl0)
    have ha := low_affine L Q
    linarith [mul_nonneg hQ0 hs]
  · rw [if_neg h]
    have h19 : 19≤L := by
      by_contra! hc
      have hm := epCutoff_mono hc.le
      have hh : epCutoff L≤100000 := by linarith [cutoff19]
      exact h hh
    have hbase : narrowHighBudget 1 (epCutoff L)<lemma30Target L 1 := by
      by_cases h32 : L≤32
      · exact highCompact h19 h32
      · exact highTail (le_of_lt (lt_of_not_ge h32))
    have hs : 0≤highSlope L := highSlopeBase.le.trans (highSlope_mono h19)
    have ha := high_affine L Q
    linarith [mul_nonneg hQ0 hs]

-- Original actual finite sum, original strict coefficient, no
-- supplied numerical certificate or additional analytical hypothesis.
theorem actual_lemma30 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 3≤q) (hp : χ.IsPrimitive)
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {x : ℝ} (hx : 2≤x) :
    ‖∑ r ∈ closedHeightZeros (LZeros (LSeam_of (show 1<q by omega) hp))
        (epCutoff (Real.log x)),
      (zeroMultL χ r:ℂ)*((x:ℂ)^r/r)‖ <
      Real.sqrt x*lemma30Target (Real.log x) (Real.log (q:ℝ)) := by
  have hx0 : 0<x := by linarith
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hQ : 1≤Real.log (q:ℝ) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<3) hqR
    linarith [Real.log_three_gt_d9]
  have hU : b≤epCutoff (Real.log x) := by
    unfold epCutoff b
    linarith [Real.exp_pos (0.577*Real.log x)]
  have H := actual_narrow_height_budget χ (show 1<q by omega) hp hGRH hx0 hU
  have Hs := lemma30_scalar (Real.log_le_log (by norm_num : (0:ℝ)<2) hx) hQ
  exact H.trans_lt (mul_lt_mul_of_pos_left Hs (Real.sqrt_pos.2 hx0))

#print axioms lemma30_scalar
#print axioms actual_lemma30
end Dashi.GRHEPNarrowHeightScalarExact
