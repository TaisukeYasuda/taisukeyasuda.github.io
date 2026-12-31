import * as React from 'react';

const Header = () => (
  <section className="header">
    <div className="row">
      <div className="eight columns">
        <h1 className="header-title">
          <span className="header-title__strong">Taisuke</span> Yasuda
        </h1>
        <p>
          I am a Member of Technical Staff at <a href="https://x.ai/">xAI</a>.
        </p>
        <p>
          I received my PhD in computer science in May 2024 at{' '}
          <a href="https://csd.cmu.edu/">Carnegie Mellon University</a>, advised by{' '}
          <a href="https://www.cs.cmu.edu/~dwoodruf/">David Woodruff</a>. I worked in the{' '}
          <a href="http://theory.cs.cmu.edu/">CS Theory Group</a>, with a focus on algorithms for linear
          algebra, geometry, statistics, and machine learning.
        </p>
        <p>
          Previously, I was a Member of Research Staff at <a href="https://voleon.com/">The Voleon Group</a>,
          a Research Intern in the{' '}
          <a href="https://research.google/teams/algorithms-optimization/">Algorithms and Optimization Group</a>{' '}
          at Google Research, and a Junior Quantitative Trader at{' '}
          <a href="https://akunacapital.com">Akuna Capital</a>.
        </p>
        <p>
          New: <a href="/grok-5-notes/">Notes by Grok 5</a> on coresets, embeddings, and column selection.
        </p>
        <div className="social-links">
          <span className="header-contact-label">Contact:</span>&emsp; yasuda.taisuke1@gmail.com
        </div>
        <p>
          <a href="https://scholar.google.com/citations?user=c62WqiEAAAAJ&hl=en&sortby=pubdate" aria-label="Google Scholar">
            <i className="ai ai-google-scholar-square ai-2x" aria-hidden="true"></i>
          </a>{' '}
          &emsp;
          <a href="https://dblp.org/pid/177/9741-2.html" aria-label="DBLP">
            <i className="ai ai-dblp ai-2x" aria-hidden="true"></i>
          </a>{' '}
          &emsp;
          <a href="https://arxiv.org/a/yasuda_t_2.html" aria-label="arXiv">
            <i className="ai ai-arxiv ai-2x" aria-hidden="true"></i>
          </a>{' '}
          &emsp;
          <a href="/docs/cv.pdf" aria-label="CV">
            <i className="ai ai-cv-square ai-2x" aria-hidden="true"></i>
          </a>
        </p>
      </div>
      <div className="four columns">
        <img src="/assets/img/tai.jpg" alt="Taisuke Yasuda" className="header-photo" width="480" height="640" fetchPriority="high" /> <br />
      </div>
    </div>

    <div className="header-clear" />
  </section>
);

export default Header;
