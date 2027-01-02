import React, { Fragment, useEffect, useMemo, useState } from 'react';

import { Pitch, PubTitle, PubVenue, SectionHeader, ToggleLink } from '../index/academics';
import { PREPRINT_GROUPS } from './preprints-data';

const Preprint = ({ paper }) => {
  const [showAbstract, setShowAbstract] = useState(() => `#${paper.id}` === window.location.hash);
  // A stable object keeps React from overwriting the rendered math.
  const abstract = useMemo(() => ({ __html: paper.abstract }), [paper.abstract]);

  useEffect(() => {
    const onHashChange = () => {
      if (`#${paper.id}` === window.location.hash) {
        setShowAbstract(true);
      }
    };
    window.addEventListener('hashchange', onHashChange);
    return () => window.removeEventListener('hashchange', onHashChange);
  }, [paper.id]);

  return (
    <li id={paper.id} className="preprint">
      <PubTitle title={paper.title} /> <br />
      {paper.author ? `${paper.author}, proofs by Grok 5` : 'Proofs by Grok 5'} <br />
      <PubVenue name={`${paper.author ? 'Preprint' : 'Note'}, ${paper.date || 'December 2026'}`} />
      <br />
      {paper.pdf ? (
        <span>
          [<a href={paper.pdf}>pdf</a>]
        </span>
      ) : (
        <span>[pdf coming soon]</span>
      )}
      {paper.code ? (
        <span>
          {' '}[<a href={paper.code}>code</a>]
        </span>
      ) : null}
      {paper.lean ? (
        <span>
          {' '}[<a href={paper.lean}>lean</a>]
        </span>
      ) : null}
      {paper.abstract ? (
        <span>
          {' '}[
          <ToggleLink onClick={() => setShowAbstract(!showAbstract)}>
            {showAbstract ? 'hide abstract' : 'abstract'}
          </ToggleLink>
          ]
        </span>
      ) : null}{' '}
      [<a href={`#${paper.id}`} aria-label="Link to this paper">link</a>]
      <br />
      <br />
      <Pitch pitch={paper.pitch} />
      {paper.abstract ? (
        <div
          id={`${paper.id}-abstract`}
          className={showAbstract ? 'preprint-abstract' : 'preprint-abstract hidden'}
          dangerouslySetInnerHTML={abstract}
        />
      ) : null}
    </li>
  );
};

const Preprints = () => (
  <section id="preprints" className="docs-section">
    <h1 className="preprints-title">
      <span className="header-title__strong">Notes</span> by Grok 5
    </h1>
    <div className="research">
      {PREPRINT_GROUPS.map((group) => (
        <Fragment key={group.heading}>
          <SectionHeader section={group.heading} />
          <ul>
            {group.papers.map((paper, index) => (
              <Fragment key={paper.id}>
                <Preprint paper={paper} />
                {index < group.papers.length - 1 ? <br /> : null}
              </Fragment>
            ))}
          </ul>
        </Fragment>
      ))}
    </div>
  </section>
);

export default Preprints;
