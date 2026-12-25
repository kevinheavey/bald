S=/tmp/claude-0/s/298421689966/scratchpad; R=$S/root3; rm -rf $R; mkdir $R; cd $S/l5/verification; export LEAN_PATH=$R
mods="ClaimStages DriverStages JoinWitness LinkReferenceProofs LinkReferenceSystemEquivalence LinkReferenceCommandProofs $(ls DriverWitness*.lean SystemExample*.lean SystemClash*.lean | sed 's/.lean//' | tr '\n' ' ')"
nice python3 ../scripts/compile-lean.py --deps $mods > $S/runs/roots3.log 2>&1; echo compiled $?
cd $R; cp $S/list/scripts/aeneas-chain.lean AeneasChain.lean; L=$(cat $S/lbin); $L -o AeneasChain.olean -i AeneasChain.ilean AeneasChain.lean
ms=$(ls *.olean | sed 's/.olean//' | grep -v AeneasChain); { echo import AeneasChain; for m in $ms; do echo import $m; done; echo -n '#check_files'; for m in $ms; do echo -n " \"$m!\""; done; echo ' #unused #graph "roots.tsv"'; } > G.lean; $L G.lean | tail -5; echo graph $?; wc -l roots.tsv
