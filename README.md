# Beyond Fit
## Residual Alignment and Bias in Synthetic Difference-in-Differences

**Junji Li** · School of Government, Peking University  
**Preliminary results · December 2026**  
This working paper is in progress. The analysis and conclusions may change.

[Manuscript](manuscript.pdf) · [Online appendix](online_appendix.pdf) · [Slides](slides.pdf) · [Technical slides](technical_slides.pdf)

### Research question

If an SDID estimate exceeds a policy threshold, how much confidence should we place in that conclusion when pretreatment fit looks good?

Under interactive fixed effects, the direction of the remaining imbalance matters. A synthetic control may differ from the treated group along several dimensions. Structural confounding depends on which of those dimensions also change between the weighted pretreatment periods and the policy period. Fit summaries can obscure whether these contributions reinforce or offset one another.

In an application to election-day registration, two historical windows yield estimated turnout gains of 4.91 and 4.72 percentage points. Under either historical calibration, the range of structurally corrected estimates includes the 3 percentage point threshold. These corrected estimates retain realized noise, so the ranges are sensitivity results, not confidence intervals for the treatment effect.

### A worked example

The [example](code/example.R) uses two controls, one treated unit and three periods. It holds the panel and fitted weights fixed while varying the allowed magnitude of an additional confounding term. Run the following commands from the directory containing this README with base R and Python 3.9 or later on your path.

```sh
cd code
Rscript --vanilla example.R
```

With zero training noise, the corrected contrast starts at 0.125. At a sensitivity radius of 0.125, the lower endpoint touches zero. At 0.25, the range spans both signs. The script checks that the rule returns `retain`, `abstain` and `abstain`, respectively, for a claim of strict positivity.

The [R implementation](code/rq2_rank_one.R) calls a [Python arithmetic backend](code/certify.py) that uses the standard library. This example illustrates the rank-one sensitivity analysis. The full simulation and empirical replication files referenced in the appendix are outside this preliminary release.

### Formal proofs

The [Lean 4 supplement](lean/README.md) covers selected mathematical results, including the finite Gaussian risk comparison and the equivalence of matched low-rank reports. The [proof guide](lean/COVERAGE.md) links each result to its hypotheses and proof. These formalizations follow an earlier draft and do not verify the full revised manuscript or empirical analysis.

### AI assistance and author verification

I used ChatGPT to polish the English prose and to assist with parts of the mathematical derivations. I manually reviewed the edited text and checked the AI-assisted derivations. I take responsibility for the analysis and any remaining errors.

## Citation

If you use this work in your research, please cite it as follows:

Li, Junji. 2026. “Beyond Fit: Residual Alignment and Bias in Synthetic Difference-in-Differences.” Working Paper.  
https://github.com/junji-li/beyondfit

This is a preliminary working paper and is subject to revision.

## License

The [MIT License](code/LICENSE) applies only to the source code in `code/`.

The manuscript, online appendix, slides, Lean supplement and other materials are © 2026 Junji Li. All rights reserved.

## Contact

Junji Li · [lijunji26@stu.pku.edu.cn](mailto:lijunji26@stu.pku.edu.cn)
