/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatLeibnizCore

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Compat

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TatePosDeltaReconcile

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.ResCupCompat

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.RestrictionNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CorestrictionNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.ContinuousDelta

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TateNegOnePresentation

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.DeflationTateNegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.DeflationTateNegBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.DeflationTateNeg

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.DeflationFiberSum

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerCorProjection

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerDualColumn

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerColumnDelta

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerColumnDeltaProfinitePi

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.HomLayerFinGen

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.HomLayerFinGenRep

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.UNSurjHypProvider

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.UNLayerFunctorialBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerEvalPairingBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerEvalPairingBridgeSwappedAlpha

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerEvalPairingBridgeSwappedAlphaSeam

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerEvalPairingBridgeTorsion

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerEvalPairingBridgeTorsionDelta

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerEvalPairingBridgeTorsionDeltaGeneric

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerEvalPairingAssembly

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerDualColumnDeltaNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerTerm2FirstFactor

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaFstLCCore

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaFstLC

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatEvalDeltaDivisiblePosLC

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatEvalDeltaDivisibleSeamLC

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TatePosLayerCoproj

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatLayerDeltaBothPosLC

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatLayerDeltaBothSeamPosLC

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatLayerDeltaBothSeamPosCts

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerCupToDiagonal

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDisc

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage1

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage1NegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2Pass

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2NegFactor

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2NegFactorNegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscSeamZeroRepr

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscSeamZeroReprAt

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscSeamStage2aChain

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscSeamStage2aPass

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscSeamZeroPackage

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2bFactor

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2AhatConn

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2PosConn

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CtsDeltaWholeGroup

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosDiscRepr

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatNegDiscRepr

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatNegDiscReprBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatCommonLayer

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatCommonLayerNegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosDiscBothHeart

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosLayerDatumBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosLayerModelBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosLayerModelBridgeComparison

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosLayerModelBridgeInf

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosLayerModelBridgeLayerModel

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeflLayerBotRelabel

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeflLayerBothProfinite

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeflLayerBothProfiniteApply

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeflLayerBothProfiniteNegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2PassNegOneBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2PassNegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2NegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.SeamCtsEngineInputS

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.SeamCtsEngineInputT


/-!
# Part 8: the profinite cup product (aggregator)

This module re-exports the Part 8 development (`profinite-cup`). Currently it
gathers the continuous-cochain description of the connecting map
(`ContinuousDelta.lean`, `profinite-cup:cts-delta`).
-/

@[expose] public section
