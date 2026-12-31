import React, { useEffect, useLayoutEffect, useRef, useState } from 'react';
import { createRoot } from 'react-dom/client';

import Footer from './components/index/footer';
import Preprints from './components/preprints/preprints';
import './css/skeleton.css';
import './css/style.css';
import './css/index.css';
import './css/preprints.css';
import { renderMath } from './lib/math';

const App = () => {
  const containerRef = useRef(null);
  const [mathReady, setMathReady] = useState(false);

  useLayoutEffect(() => {
    renderMath(containerRef.current);
    setMathReady(true);
  }, []);

  useEffect(() => {
    if (!mathReady || !window.location.hash) {
      return;
    }
    const target = document.getElementById(window.location.hash.slice(1));
    if (!target) {
      return;
    }
    let moved = false;
    const scroll = () => {
      if (!moved) {
        target.scrollIntoView();
      }
    };
    const stop = () => {
      moved = true;
    };
    scroll();
    // Fonts can shift the layout after the first scroll.
    window.addEventListener('load', scroll);
    window.addEventListener('wheel', stop, { passive: true });
    window.addEventListener('touchstart', stop, { passive: true });
    window.addEventListener('keydown', stop);
    window.addEventListener('pointerdown', stop);
    if (document.fonts) {
      document.fonts.ready.then(scroll);
    }
    return () => {
      stop();
      window.removeEventListener('load', scroll);
      window.removeEventListener('wheel', stop);
      window.removeEventListener('touchstart', stop);
      window.removeEventListener('keydown', stop);
      window.removeEventListener('pointerdown', stop);
    };
  }, [mathReady]);

  return (
    <div ref={containerRef} className="container" style={{ visibility: mathReady ? 'visible' : 'hidden' }}>
      <Preprints />
      <Footer />
    </div>
  );
};

const rootElement = document.getElementById('root');

if (rootElement) {
  createRoot(rootElement).render(<App />);
}
