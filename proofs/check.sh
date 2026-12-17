#!/bin/sh
# Lean writes compiled modules only to a temporary directory.
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
lean --version
for module in LatticePost SixCodec Counts GateLimit OverlapLimit PointMass Space Ranks Bounds Modulus Interpolation \
    MaskRank MatrixRank Translation Classical Setup Residual Simulator \
    Theorem1 GameChecks Witness Distinguisher Theorem2 WideProfiles WideSimulation WideReduction WideRecovery RecoveryChecks \
    Target ForgeryGame Overlay Theorem3 WideForgery WideChecks ForgeryChecks \
    Replay Moments Collisions Kernel Solver Program Freeze Tapes Forking \
    IdealExpansion ForkChecks Selected TightFork FiberMoment ExpectedPeak \
    IdealFork WordExpansion TightChecks SecurityBudget \
    SeedBridge BridgeChecks TableBridge DirectOracle PolynomialTarget FinalRead \
    CompileStrategy DirectForgery DirectBudget DirectChecks TargetSupport \
    CoverageCounts SyndromeCounts Coverage DenseWitnesses QueryLimit \
    ChallengeRank ResponseLists ResponseTrees \
    RoundLift PublicReader PairTransfer KeyOnly OrdinaryComparison PairedTest NoSigning ExpandedComparison \
    HiddenQuery HiddenWeights QuantumOracle QuantumRejection QuantumAnnouncement QuantumProgramming QuantumBudget \
    QuantumMean QuantumPotential QuantumLayers QuantumPlay QuantumTail QuantumSwitch \
    QuantumHistory QuantumAdaptive QuantumSimulation QuantumCertificate QuantumChecks \
    QuantumFlag OddChallenge VerificationPoint QuantumForgeryGame QuantumReader QuantumPartition QuantumLift \
    QuantumReal QuantumComparison QuantumSpecial QuantumCollision QuantumForgeryChecks \
    SeedEnergy SeedMoment SeedLookup SeedStrategy SeedAdaptive SeedSetup SeedTransfer \
    SeedComparison SeedBudget SeedBytes SeedWords SeedChecks \
    StreamTable StreamView \
    StreamRoute StreamGame \
    StreamMask StreamFinite \
    StreamMonitor StreamAlarm StreamOverflow \
    StreamMoment StreamBall StreamBuffers \
    StreamComparison \
    WireRadix WireFrame \
    WireInput WireDispatch \
    WireOracle WireGame WireComparison \
    WireResponse Codec44 Recall44 Sign44 Attempt44 Adaptive44 Fixed44 Mask44 Challenge44 Bounded44 \
    Counts44 Rank44 Peak44 Simulation44 QuantumGame44 Quantum44 \
    WireHint WireSignature WirePacket \
    PublicSupport QuantumTarget QuantumTargetReader WireTarget WireTargetBudget QuantumTargetChecks \
    ResourcePaths ResourceViews IssuedIndex ResourceBudget ResourceSampling \
    ColumnBound GateCone InputQueries \
    FullColumnGame FullColumnKeys FullColumnLoss FullColumnWork Conditional128 \
    DirectPlayers Direct128 \
    RoundedReader RoundedGap RoundedSeed OrdinaryBytes HonestVerification RoundedWire \
    RoundedWork Rounded128 RoundedMoments RoundedFilter RoundedTradeoff RoundedEndpoint \
    CommitmentBinding StrongStandard StrongVerdict StrongGame StrongMatrix StrongWork StrongComparison StrongPackets \
    StrongPlayer StrongSecurity \
    BaselineDecision BaselineInputs BaselineRelations \
    BaselineOrdinary BaselineSetup BaselineReady BaselineComparison BaselineMargin; do
    echo "Checking $module.lean"
    source_file="$module.lean"
    root=.
    if [ "$module" = QuantumGame44 ]; then
        source_file="$build/$module.lean"
        root="$build"
        sh quantum44.sh > "$source_file"
    fi
    lean --root="$root" -DwarningAsError=true -o "$build/$module.olean" "$source_file" > "$build/log" 2>&1 || {
        cat "$build/log"
        exit 1
    }
    cat "$build/log"
    if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' "$build/log"; then
        exit 1
    fi
done

# Optional executable comparisons use the clean build above.
if [ "${1:-}" = "--wire" ]; then
    PYTHONDONTWRITEBYTECODE=1 python3 ../tests/wire_interface.py
fi
